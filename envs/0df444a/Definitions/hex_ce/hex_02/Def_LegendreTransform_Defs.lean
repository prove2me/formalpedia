-- Prove2me | Definitions.hex_ce.hex_02.Def_LegendreTransform_Defs
-- name    : LegendreTransform_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-17T19:48:41.36662+00:00
-- url     : https://prove2.me/theorems/ce024140-1072-53c6-953e-4b0c08414bd6
-- title:
--   Legendre transform (smooth strictly convex case)
-- statement:
--   The Legendre transform of a smooth strictly convex function f with bijective derivative: legendre f p = p * (f')⁻¹(p) - f((f')⁻¹(p)), where (f')⁻¹ is the functional inverse of the derivative (Function.invFun (deriv f)). This is the blog's eq. (1).
-- source:
--   https://blog.jessriedel.com/2017/06/28/legendre-transform/

import Mathlib

namespace LegendreTransform

open Function

/-- The Legendre transform of a smooth strictly convex function `f` with bijective derivative:
`g(p) = p · (f')⁻¹(p) - f((f')⁻¹(p))`, where `(f')⁻¹` is the functional inverse of the derivative
(the blog's eq. (1), with extremal point `x(p) = (f')⁻¹(p)`). -/
noncomputable def legendre (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  p * invFun (deriv f) p - f (invFun (deriv f) p)

end LegendreTransform


