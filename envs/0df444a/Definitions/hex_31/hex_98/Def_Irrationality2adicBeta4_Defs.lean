-- Prove2me | Definitions.hex_31.hex_98.Def_Irrationality2adicBeta4_Defs
-- name    : Irrationality2adicBeta4_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-08T23:16:24.485602+00:00
-- url     : https://prove2.me/theorems/319807ea-21c6-5323-ad7d-ab8e7349c1b1
-- title:
--   2-adic Dirichlet beta value β₂(4) and 2-adic irrationality measure
-- statement:
--   Definitions for the irrationality of $\beta_2(4)$: the primitive odd character $\chi_{-4}$, the generalized Bernoulli numbers $B_{m,\chi_{-4}}$, the interpolating sequence $\beta(4-2^r)=-B_{2^r-3,\chi_{-4}}/(2^r-3)$ and its limit $\beta_2(4)\in\mathbb Q_2$, and the 2-adic irrationality measure $\mu(\xi)$ (infimum of admissible exponents). Transcribed from the source ChallengeDefs.lean.
-- source:
--   Prince Anand, Irrationality of the 2-adic Dirichlet beta value beta_2(4), Dec 2026, https://github.com/princeanand099/irrationality-2adic-beta4-lean4 (comparator/ChallengeDefs.lean, Challenge.lean)

import Mathlib

open Filter Topology

namespace Irrationality2adicBeta4

/-- The primitive odd Dirichlet character `χ_{-4}` of conductor 4. -/
def chiNeg4 (m : ℕ) : ℚ :=
  if m % 2 = 0 then 0 else if m % 4 = 1 then 1 else -1

/-- The `m`-th generalized Bernoulli number attached to `χ_{-4}`:
    `B_{m, χ_{-4}} = 4^{m - 1} (B_m(1/4) - B_m(3/4))`. -/
noncomputable def genBernoulliChiNeg4 (m : ℕ) : ℚ :=
  (4 : ℚ) ^ (m - 1) *
    ((Polynomial.bernoulli m).eval (1 / 4 : ℚ) - (Polynomial.bernoulli m).eval (3 / 4 : ℚ))

/-- The interpolating sequence `r ↦ β(4 - 2^r) = -B_{2^r - 3, χ_{-4}} / (2^r - 3)` in `ℚ_[2]`. -/
noncomputable def beta2At4Seq (r : ℕ) : ℚ_[2] :=
  let m : ℕ := 2 ^ r - 3
  ((-genBernoulliChiNeg4 m / (m : ℚ) : ℚ) : ℚ_[2])

/-- The Kubota–Leopoldt 2-adic Dirichlet beta value `β₂(4) = lim_{r→∞} β(4 - 2^r) ∈ ℚ₂`. -/
noncomputable def beta2At4 : ℚ_[2] :=
  Filter.limUnder Filter.atTop beta2At4Seq

/-- Predicate asserting that `μ > 0` is an admissible 2-adic irrationality exponent for `ξ ∈ ℚ_[2]`:
    `|ξ - p/q|₂ ≥ max{|p|, |q|}^{-μ}` for all integers `p, q` with `q ≥ 1` and
    `max{|p|, |q|}` sufficiently large. -/
def IsTwoAdicIrrationalityExponent (ξ : ℚ_[2]) (μ : ℝ) : Prop :=
  0 < μ ∧ ∃ H0 : ℕ, ∀ (p q : ℤ), 1 ≤ q →
    H0 ≤ max p.natAbs q.natAbs →
    (max p.natAbs q.natAbs : ℝ) ^ (-μ) ≤ ‖ξ - (p : ℚ_[2]) / (q : ℚ_[2])‖

/-- The 2-adic irrationality measure `μ(ξ) ∈ ℝ≥0∞`: the infimum of all real `μ > 0`
    satisfying `IsTwoAdicIrrationalityExponent ξ μ`. -/
noncomputable def twoAdicIrrationalityMeasure (ξ : ℚ_[2]) : ENNReal :=
  sInf { x : ENNReal | ∃ μ : ℝ, x = ENNReal.ofReal μ ∧ IsTwoAdicIrrationalityExponent ξ μ }

end Irrationality2adicBeta4


