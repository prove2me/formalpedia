-- Prove2me | Definitions.hex_0e.hex_43.Def_LL_PintzG1201_GR
-- name    : LL_PintzG1201_GR
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-01T08:56:55.443631+00:00
-- url     : https://prove2.me/theorems/0e43ad5c-dfc3-5ef8-b448-154f5ce12948
-- title:
--   The Laplace transform $G(y)$ on the real line
-- statement:
--   For real $y$, $G(y) = \int_0^2 e^{-yu} g(u)\,du$ as a real integral; it equals the real part of the complex transform at $y$ and is positive.

import Mathlib
import Definitions.hex_62.hex_65.Def_LL_PintzG1201_gP

namespace LL_PintzG1201

noncomputable section

open Finset

noncomputable def GR (y : ℝ) : ℝ := ∫ u in (0 : ℝ)..2, Real.exp (-y * u) * gP u

end

end LL_PintzG1201


