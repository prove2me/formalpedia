-- Prove2me | Definitions.hex_ba.hex_c5.Def_V2T42_T2Num
-- name    : V2T42_T2Num
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T05:43:10.89769+00:00
-- url     : https://prove2.me/theorems/bac57ff8-acd3-5189-a713-46795f9aa241
-- title:
--   V2T42_T2Num
-- statement:
--   The numerical constants used in the kernel-checked evaluation of the integrals of $g_2$ over $(1,10^4]$ ([H, (5.31)]).

import Mathlib

/-!
# The numerical constants of [H, (5.31)]: `D = 10^30`, `Ifin`, `Jfin`
-/

namespace TernaryGoldbach.MinorArcs

/-- Denominator scale `D = 10^30`. -/
def D : ℕ := 10 ^ 30

/-- Numerator of the rational lower/upper bound for `∫₁^{10⁴} g₂/y`. -/
def Ifin : ℤ := 1442305043071741356929337106029717587029646414197648482569251

/-- Numerator of the rational bound for `∫₁^{10⁴} |g₂|`. -/
def Jfin : ℕ := 9218553783470309560072038260070108962893361103201224033363762

end TernaryGoldbach.MinorArcs


