-- Prove2me | Definitions.hex_1d.hex_57.Def_LL_PintzG1201_Gc
-- name    : LL_PintzG1201_Gc
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-01T08:56:33.239254+00:00
-- url     : https://prove2.me/theorems/1d572f8f-88ff-54fa-98b4-024a51e47ac2
-- title:
--   The Laplace transform $G(z) = \int_0^2 e^{-zu} g(u)\,du$, complex argument
-- statement:
--   For complex $z$, $G(z) = \int_0^2 e^{-zu} g(u)\,du$, the interval integral over $[0,2]$ of $e^{-zu}$ times the weight $g$; display (4.19) on page 14 of Pintz, arXiv:1804.09084v2.

import Mathlib
import Definitions.hex_62.hex_65.Def_LL_PintzG1201_gP

namespace LL_PintzG1201

noncomputable section

open Finset

noncomputable def Gc (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..2, Complex.exp (-z * u) * (gP u : ℂ)

end

end LL_PintzG1201


