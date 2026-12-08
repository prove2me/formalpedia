-- Prove2me | Definitions.hex_a4.hex_ec.Def_NLTMGauged_Expansion
-- name    : NLTMGauged_Expansion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:22.720981+00:00
-- url     : https://prove2.me/theorems/a4ecf627-af16-5a33-8def-f0a91ac6a5d8
-- title:
--   Hamming weights, (co)homological distance and (co)cycle expansion constants ε_δ, ε_∂ (Eq. (122))
-- statement:
--   For a matrix $\delta$ over a field $F$: `ExpansionGE δ ε` means $\epsilon_\delta\ge\varepsilon$, i.e. $|\delta x|\ge\varepsilon\,\mathrm{dist}(x,\ker\delta)$ for every $x$, the defining inequality of Eq. (122); applied to $\partial_j=(\delta^{j-1})^T$ it is the cycle expansion $\epsilon_\partial(j)$. `NontrivialWeightGE dIn dOut D` means every vector in $\ker d_{\rm out}$ not in $\mathrm{Im}\,d_{\rm in}$ has Hamming weight at least $D$, the (co)homological distance bound of Eq. (124). Weights count nonzero $F$-coordinates.
--
--   **Formalization Note** The minimum of Eq. (122) is replaced by the equivalent universal inequality, which is vacuous when $\delta=0$ (where the paper's minimum is over an empty set).
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Appendix B.4, Eqs. (122)-(124), p. 24

import Mathlib

/-!
# Hamming weights, distances and (co)cycle expansion (Eq. (122))

arXiv:2609.40220v1, Appendix B.4, Eqs. (122)-(124), p. 24 (PDF 26).

For linear maps between coordinate spaces over a field `F` (matrices), weights count nonzero
`F`-coordinates.

* `ExpansionGE δ ε`: `ε_δ ≥ ε`, i.e. `|δ x| ≥ ε · dist(x, ker δ)` for every `x`
  (Eq. (122): `ε_δ = min_{x ∉ ker δ} |δx| / dist(x, ker δ)`); for a boundary map `∂_j = (δ^{j−1})ᵀ`
  it is the cycle expansion `ε_∂(j)`.
* `NontrivialWeightGE dIn dOut D`: every vector in `ker dOut` but not in `range dIn` has weight
  `≥ D` (the (co)homological distance in the middle degree is at least `D`, as in Eq. (124)).
-/

open Matrix

namespace NLTMGauged

open scoped Classical in
/-- Hamming weight: the number of nonzero coordinates. -/
noncomputable def fwt {F ι : Type} [Zero F] [Fintype ι] (x : ι → F) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- `ε_δ ≥ ε`: every `x` has some `k ∈ ker δ` with `ε |x − k| ≤ |δ x|`. -/
def ExpansionGE {F α β : Type} [Field F] [Fintype α] [Fintype β] (δ : Matrix β α F) (ε : ℝ) :
    Prop :=
  ∀ x : α → F, ∃ k : α → F, δ *ᵥ k = 0 ∧ ε * (fwt (x - k) : ℝ) ≤ (fwt (δ *ᵥ x) : ℝ)

/-- Every element of `ker dOut \ range dIn` has weight at least `D`. -/
def NontrivialWeightGE {F α β γ : Type} [Field F] [Fintype α] [Fintype β] [Fintype γ]
    (dIn : Matrix β α F) (dOut : Matrix γ β F) (D : ℝ) : Prop :=
  ∀ z : β → F, dOut *ᵥ z = 0 → (¬ ∃ y : α → F, dIn *ᵥ y = z) → D ≤ (fwt z : ℝ)

end NLTMGauged


