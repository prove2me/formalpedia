-- Prove2me | solution 1 for QuadraticForm.isTotallyIsotropic_iff_restrict_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:56:04.77052+00:00
-- url     : https://prove2.me/submissions/5a8bd44b-5c72-4b9c-8872-e9102a4f16f7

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
theorem _root_.solution (Q : QuadraticForm R M) (W : Submodule R M) :
    Q.IsTotallyIsotropic W ↔ Q.restrict W = 0 := by
  constructor
  · intro hW
    ext x
    exact hW x
  · intro hW x
    simpa using DFunLike.congr_fun hW x
end QuadraticForm
