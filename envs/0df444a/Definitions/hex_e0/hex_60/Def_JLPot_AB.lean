-- Prove2me | Definitions.hex_e0.hex_60.Def_JLPot_AB
-- name    : JLPot_AB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T20:03:44.641157+00:00
-- url     : https://prove2.me/theorems/e06025f5-3396-54c9-a69b-227ffba8dba1
-- title:
--   Hazard rates of the bid CDFs (Jin–Lu potential argument)
-- statement:
--   Auxiliary hazard-rate quantities for the Jin–Lu potential argument, defined from the bid CDFs $B_w$ of the framework `JLPot_Framework`:
--
--   1. $r_w(b)=\dfrac{B_w'(b)}{B_w(b)}$, the hazard rate of bidder $w$'s bid (`rate`; $B_w'$ is the derivative, $0$ where it does not exist);
--   2. $S(b)=\sum_w r_w(b)=F'(b)/F(b)$, the hazard rate of the highest bid (`srate`);
--   3. $\ell(b)=b+\dfrac1{S(b)}=b+\dfrac{F(b)}{F'(b)}$ (`ell`), the lower bound on the value of a bidder who wins with bid $b$.
--
--   **Formalization Note** Division by zero is $0$ in Lean, so $\ell(b)=b$ where $S(b)=0$.
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761; step of our potential-function proof of the main theorem (Dutch-auction loss accounting)

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory Set

namespace JLPotAB
open JLPot

variable {n : ℕ}

/-- Hazard rate `B_w'(b) / B_w(b)` of bidder `w`'s bid CDF. -/
noncomputable def rate (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (w : Fin (n + 1)) (b : ℝ) : ℝ :=
  deriv (bidCDF μ w) b / bidCDF μ w b

/-- Total hazard rate `S(b) = Σ_w B_w'(b)/B_w(b) = F'(b)/F(b)`. -/
noncomputable def srate (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (b : ℝ) : ℝ := ∑ w, rate μ w b

/-- Winner value lower bound `ℓ(b) = b + F(b)/F'(b) = b + 1/S(b)`. -/
noncomputable def ell (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (b : ℝ) : ℝ := b + 1 / srate μ b

end JLPotAB


