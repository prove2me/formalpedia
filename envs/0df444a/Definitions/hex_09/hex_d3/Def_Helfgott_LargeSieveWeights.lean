-- Prove2me | Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
-- name    : Helfgott_LargeSieveWeights
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-07T14:54:41.938413+00:00
-- url     : https://prove2.me/theorems/09d30f40-a490-5cb2-8f64-a3daf581d942
-- title:
--   Large-sieve major-arc weight G_q (book normalisation)
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/LargeSievePrimes.lean:30 Gq

import Mathlib
open scoped ArithmeticFunction.Moebius

namespace Helfgott

/-- G_q(R) = sum_{r <= R, (r,q)=1} mu(r)^2 / phi(r)  [H, (12.2)]. -/
noncomputable def Gq (q : ℕ) (R : ℝ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r q),
    ((ArithmeticFunction.moebius r : ℝ) ^ 2) / Nat.totient r

end Helfgott


