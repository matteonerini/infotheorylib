/-
Copyright (c) 2026 Matteo Nerini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Nerini
-/
module

public import InfoTheoryLib.Entropy.Fano
public import InfoTheoryLib.MutualInformation.Block

/-!
# Deterministic recovery from block entropy equality

A block `X(t)` adds no entropy to a block `X(s)` exactly when `X(t)` is a function of `X(s)` on
the support of the law. The two blocks may overlap and their alphabets may differ. This is the
block form of `condEntropy_eq_zero_iff`, using the identification of `H(X(s), X(t))` with
`H(X(s ∪ t))` from `rvEquiv_blockRV_union`.

## Main statements

* `blockEntropy_union_eq_iff`: `H(X(s ∪ t)) = H(X(s))` iff `X(t)` can be decoded from `X(s)` on
  the support of the law.
* `blockEntropy_insert_eq_iff`: `H(X(insert i s)) = H(X(s))` iff `Xᵢ` can be decoded from `X(s)`
  on the support of the law.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][cover2006], Section 2.10
* [R. W. Yeung, *Information Theory and Network Coding*][yeung2008], Section 2.1
-/

open Real Finset

@[expose] public noncomputable section

namespace InfoTheory

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
variable {μ : Ω → ℝ} {X : ∀ i, Ω → A i}

/-- A second block adds no entropy exactly when it can be decoded from the first block on the
support of the law. The two blocks may overlap. -/
theorem blockEntropy_union_eq_iff (hμ : IsPMF μ) (s t : Finset ι) :
    blockEntropy μ X (s ∪ t) = blockEntropy μ X s ↔
      ∃ g : (∀ j : s, A j) → (∀ k : t, A k),
        ∀ ω, μ ω ≠ 0 → blockRV X t ω = g (blockRV X s ω) := by
  rw [← condEntropy_eq_zero_iff hμ, condEntropy_eq_sub hμ,
    (rvEquiv_blockRV_union X s t).entropy_eq hμ, sub_eq_zero]
  rfl

/-- Adding a coordinate preserves block entropy exactly when the observed block determines that
coordinate on the support of the law. -/
theorem blockEntropy_insert_eq_iff (hμ : IsPMF μ) (s : Finset ι) (i : ι) :
    blockEntropy μ X (insert i s) = blockEntropy μ X s ↔
      ∃ g : (∀ j : s, A j) → A i, ∀ ω, μ ω ≠ 0 → X i ω = g (blockRV X s ω) := by
  have h := ((RVEquiv.refl (blockRV X s)).pair (rvEquiv_blockRV_singleton X i)).trans
    (rvEquiv_blockRV_union X s {i})
  rw [← condEntropy_eq_zero_iff hμ, condEntropy_eq_sub hμ, h.entropy_eq hμ,
    sub_eq_zero, Finset.union_singleton]
  rfl

end InfoTheory
