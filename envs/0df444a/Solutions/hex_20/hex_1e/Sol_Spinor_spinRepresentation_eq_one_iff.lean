-- Prove2me | solution 1 for Spinor.spinRepresentation_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:59:07.431981+00:00
-- url     : https://prove2.me/submissions/2c06e092-5933-4a68-811a-35b1e19d27fe

import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot


attribute [local simp] Spinor.spinRepresentation_apply

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution (x : spinGroup Q) :
    spinRepresentation Q x = 1 ↔ x = 1 := by
  constructor
  · intro hx
    exact spinRepresentation_injective (Q := Q) (by simpa using hx)
  · intro hx
    rw [hx]
    simp
end Spinor
