-- Prove2me | Definitions.hex_26.hex_77.Def_Prove2MeThueMorsePositiveExceptions
-- name    : Prove2MeThueMorsePositiveExceptions
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:39:26.425231+00:00
-- url     : https://prove2.me/theorems/267793c7-939f-5e48-8d6f-9e275b1d4b4f
-- title:
--   Gawron–Miska–Ulas positive densities of Thue–Morse sign exceptions — definitions
-- statement:
--   The coefficient is obtained by ordinary convolution of m copies of the sign series. The sign of coefficient n in one copy is (−1) to the number of ones in its binary representation. Lower density is measured in the input n, with zero counted as a sign distinct from both nonzero signs.
-- source:
--   Gawron, Miska and Ulas, Arithmetic properties of coefficients of powers of the Thue–Morse generating series, Conjecture 5.8, https://arxiv.org/pdf/1703.01955

import Mathlib

namespace Prove2MeThueMorsePositiveExceptions

def thueSign (n : ℕ) : ℤ := (-1 : ℤ)^((Nat.digits 2 n).sum)

def coefficient : ℕ → ℕ → ℤ
  | 0, n => if n=0 then 1 else 0
  | m+1, n => ∑ j ∈ Finset.range (n+1), thueSign j * coefficient m (n-j)

def signInt (x : ℤ) : ℤ := if 0<x then 1 else if x<0 then -1 else 0

noncomputable def exceptionProportion (j N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter (fun n => signInt (coefficient 2 (3*n+j)) ≠ (-1 : ℤ)^j)).card : ℝ)/N

noncomputable def exceptionLowerDensity (j : ℕ) : ℝ :=
  Filter.liminf (exceptionProportion j) Filter.atTop

end Prove2MeThueMorsePositiveExceptions


