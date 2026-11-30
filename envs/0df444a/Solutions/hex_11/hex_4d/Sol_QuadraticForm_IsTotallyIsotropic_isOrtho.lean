-- Prove2me | solution 1 for QuadraticForm.IsTotallyIsotropic.isOrtho
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:55:45.513201+00:00
-- url     : https://prove2.me/submissions/c3ef97c2-df91-4db4-a4e6-6c2b8f9e760e

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot

set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace QuadraticForm
namespace IsTotallyIsotropic
theorem _root_.solution {Q : QuadraticForm R M} {W : Submodule R M}
    (hW : Q.IsTotallyIsotropic W) (x y : W) :
    Q.IsOrtho x y := by
  rw [QuadraticMap.isOrtho_def]
  have hxy : Q (x + y : W) = 0 := hW (x + y)
  have hx : Q x = 0 := hW x
  have hy : Q y = 0 := hW y
  simpa [hx, hy] using hxy
end IsTotallyIsotropic
end QuadraticForm
