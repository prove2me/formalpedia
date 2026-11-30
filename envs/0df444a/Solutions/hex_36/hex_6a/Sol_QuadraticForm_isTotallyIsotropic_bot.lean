-- Prove2me | solution 1 for QuadraticForm.isTotallyIsotropic_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:54:59.054271+00:00
-- url     : https://prove2.me/submissions/cf0b702e-5241-4b4e-b5d6-ea148cd75854

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic

set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace QuadraticForm
theorem _root_.solution (Q : QuadraticForm R M) :
    Q.IsTotallyIsotropic (⊥ : Submodule R M) := by
  intro x
  have hx : (x : M) = 0 := by
    exact congrArg Subtype.val (Subsingleton.elim x 0)
  simp [hx]
end QuadraticForm
