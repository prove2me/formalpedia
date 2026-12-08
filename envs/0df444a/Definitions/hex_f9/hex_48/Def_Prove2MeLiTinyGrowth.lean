-- Prove2me | Definitions.hex_f9.hex_48.Def_Prove2MeLiTinyGrowth
-- name    : Prove2MeLiTinyGrowth
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:01.448908+00:00
-- url     : https://prove2.me/theorems/f9484c9a-ac64-5a66-9043-dde624b081ef
-- title:
--   Merlini–Sala–Sala tiny Li–Keiper coefficients violate subpower growth — definitions
-- statement:
--   The analytic factor removes the pole at zero with value one. The analytic logarithm near zero has value zero there. The tiny coefficient equals n times the ordinary Taylor coefficient.
-- source:
--   Merlini, Sala and Sala, A numerical comment on the “tiny” oscillations and a heuristic “conjecture”, conclusion, and arXiv:1907.01903 introduction, https://arxiv.org/pdf/1903.06233

import Mathlib

namespace Prove2MeLiTinyGrowth

noncomputable def analyticFactor (z : ℂ) : ℂ :=
  if z = 0 then 1 else (z/(1-z)) * riemannZeta ((1-z)⁻¹)

noncomputable def tiny (n : ℕ) : ℂ :=
  (n : ℂ) * iteratedDeriv n (fun z => Complex.log (analyticFactor z)) 0 /
    (n.factorial : ℂ)

end Prove2MeLiTinyGrowth


