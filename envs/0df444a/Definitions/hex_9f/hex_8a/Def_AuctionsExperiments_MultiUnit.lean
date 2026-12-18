-- Prove2me | Definitions.hex_9f.hex_8a.Def_AuctionsExperiments_MultiUnit
-- name    : AuctionsExperiments_MultiUnit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:55.619338+00:00
-- url     : https://prove2.me/theorems/9f8ac32d-9599-5c0b-813b-8fe93e207cd0
-- title:
--   Section 5.3, p. 27 — multi-unit VCG (uniform-price) and discriminatory auctions
-- statement:
--   With $m$ identical units and unit-demand buyers submitting one bid each, the $m$ highest-ranked bidders receive a unit. Under the VCG (uniform-price) auction they all pay the $(m+1)$-th highest bid $b_{(m+1)}$; under the discriminatory auction each pays her own bid $b_{(\ell)}$; the others pay nothing. Symmetric monotone equilibria are defined as in Section 2 (private values i.i.d. $F_\theta$).
-- source:
--   arXiv:2609.21168v1, Section 5.3, p. 27

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace AuctionsExperiments

/-! Multi-unit auctions (Section 5.3, p. 27, of arXiv:2609.21168v1): `m` identical units,
unit-demand buyers, each submitting a single bid; the `m` highest-ranked bidders receive one unit
each. -/

/-- The VCG (uniform-price) auction with `m` units: the `m` highest bidders all pay the
`(m+1)`-th highest bid `b_(m+1)`, the others pay nothing. -/
def uniformPrice (n m : ℕ) : Fin n → (Fin n → ℝ) → ℝ :=
  fun ℓ b => if ℓ.val < m then orderStat b (m + 1) else 0

/-- The discriminatory auction with `m` units: the `m` highest bidders pay their own bids
`b_(ℓ)`, the others pay nothing. -/
def discriminatory (n m : ℕ) : Fin n → (Fin n → ℝ) → ℝ :=
  fun ℓ b => if ℓ.val < m then orderStat b (ℓ.val + 1) else 0

/-- A symmetric monotone equilibrium `(β θ)` of the `m`-unit auction with payment rule `ψ`
(private values i.i.d. `F_θ`, buyers know `θ`). -/
def IsSymMonoEqUnits (E : ValueFamily) (n m : ℕ) (ψ : Fin n → (Fin n → ℝ) → ℝ)
    (tb : TieBreak n) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ∈ E.Θ, IsSymMonoEqAt (standardMech ψ tb m) privateVal
    (fun i v => iidGiven (E.valueLaw θ) i v) (E.I θ) (β θ)

end AuctionsExperiments


