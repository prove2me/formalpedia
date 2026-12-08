-- Prove2me | Definitions.hex_9f.hex_50.Def_Prove2MeThueMorseValuation
-- name    : Prove2MeThueMorseValuation
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:39:39.959359+00:00
-- url     : https://prove2.me/theorems/9f505836-8812-52b5-8384-5a25ff733882
-- title:
--   Gawron–Miska–Ulas Thue–Morse valuation block counterexamples — definitions
-- statement:
--   The coefficient is obtained by ordinary convolution of m copies of the sign series. The sign of coefficient n in one copy is (−1) to the number of ones in its binary representation. Valuation counts the multiplicity of the factor two in the absolute value.
-- source:
--   Gawron, Miska and Ulas, Arithmetic properties of coefficients of powers of the Thue–Morse generating series, Conjecture 5.2, https://arxiv.org/pdf/1703.01955

import Mathlib

namespace Prove2MeThueMorseValuation

def thueSign (n : ℕ) : ℤ := (-1 : ℤ)^((Nat.digits 2 n).sum)

def coefficient : ℕ → ℕ → ℤ
  | 0, n => if n=0 then 1 else 0
  | m+1, n => ∑ j ∈ Finset.range (n+1), thueSign j * coefficient m (n-j)

noncomputable def valuation (x : ℤ) : ℕ := x.natAbs.factorization 2

end Prove2MeThueMorseValuation


