-- Prove2me | solution 1 for CubicSurface27.cayley_salmon_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:40:37.68907+00:00
-- url     : https://prove2.me/submissions/65065f18-1e66-4b10-8ddd-31b1197e447f

import Mathlib
import Definitions.hex_cd.hex_b2.Def_cubic_surface_27_layer
import Theorems.hex_38.hex_15.Thm_CubicSurface27_transverse_implies_twenty_seven
import Theorems.hex_30.hex_6b.Thm_CubicSurface27_smooth_implies_transverse
namespace CubicSurface27

theorem _root_.solution (F : MvPolynomial (Fin 4) ℂ)
    (hF : IsCubicForm F) (hsm : IsSmoothCubic F) :
    (linesOf F).ncard = 27 := by
  first
  | exact (CubicSurface27.transverse_implies_twenty_seven F hF (CubicSurface27.smooth_implies_transverse F hF hsm))
  | (intros; exact (CubicSurface27.transverse_implies_twenty_seven F hF (CubicSurface27.smooth_implies_transverse F hF hsm)))
  | (apply CubicSurface27.smooth_implies_transverse <;> first | assumption | infer_instance)

end CubicSurface27
