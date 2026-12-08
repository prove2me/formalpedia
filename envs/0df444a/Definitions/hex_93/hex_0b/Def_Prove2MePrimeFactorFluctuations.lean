-- Prove2me | Definitions.hex_93.hex_0b.Def_Prove2MePrimeFactorFluctuations
-- name    : Prove2MePrimeFactorFluctuations
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T07:18:41.124873+00:00
-- url     : https://prove2.me/theorems/930b74c2-d9cc-56e3-b465-c144f33f9fd9
-- title:
--   Pomerance–Sárközy arithmetic fluctuation laws — definitions
-- statement:
--   The arithmetic count uses distinct prime factors and the strict inequality. Empirical probabilities use the first X positive integers. The Gaussian density has mean zero and variance 1/√π.
-- source:
--   Erdős, Pomerance and Sárközy, On locally repeated values of certain arithmetic functions III, §3 after Theorem 3.2, https://users.renyi.hu/~p_erdos/1987-15.pdf#page=5

import Mathlib

namespace Prove2MePrimeFactorFluctuations

def arithmeticCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m => n < m + m.primeFactors.card)).card

noncomputable def quarterRoot (n : ℕ) : ℝ :=
  let L := Real.log (Real.log n)
  ((arithmeticCount n : ℝ) - L) / L^((1 : ℝ) / 4)

noncomputable def sqrtScaled (n : ℕ) : ℝ :=
  let L := Real.log (Real.log n)
  ((arithmeticCount n : ℝ) - L) / Real.sqrt L

noncomputable def proportion (X : ℕ) (S : Set ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 X).filter (fun n => n ∈ S)).card : ℝ) / X

noncomputable def gaussianCDF (t : ℝ) : ℝ :=
  let v := (Real.sqrt Real.pi)⁻¹
  ∫ x in Set.Iic t, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x^2) / (2 * v))

end Prove2MePrimeFactorFluctuations


