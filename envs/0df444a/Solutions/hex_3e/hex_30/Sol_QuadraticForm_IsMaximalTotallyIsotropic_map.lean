-- Prove2me | solution 1 for QuadraticForm.IsMaximalTotallyIsotropic.map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:56:09.79937+00:00
-- url     : https://prove2.me/submissions/5feb9341-5ea5-490e-b7f7-937e6df60521

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_8e.hex_5a.Thm_QuadraticForm_IsMaximalTotallyIsotropic_isTotallyIsotropic
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot

set_option autoImplicit false
open QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace QuadraticForm
namespace IsMaximalTotallyIsotropic
theorem _root_.solution {Q : QuadraticForm R M} {W : Submodule R M}
    {M' : Type*} [AddCommGroup M'] [Module R M'] {Q' : QuadraticForm R M'}
    (hW : Q.IsMaximalTotallyIsotropic W) (e : Q.IsometryEquiv Q') :
    Q'.IsMaximalTotallyIsotropic (W.map e.toLinearMap) := by
  refine ⟨hW.isTotallyIsotropic.map e, ?_⟩
  intro U hU hle
  apply le_antisymm ?_ hle
  have hU' : Q.IsTotallyIsotropic (U.map e.symm.toLinearMap) := hU.map e.symm
  have hback : W ≤ U.map e.symm.toLinearMap := by
    intro w hw
    exact ⟨e w, hle ⟨w, hw, rfl⟩, by simp⟩
  have hEq : U.map e.symm.toLinearMap = W := hW.2 _ hU' hback
  intro u hu
  have hu' : e.symm u ∈ U.map e.symm.toLinearMap := ⟨u, hu, by simp⟩
  have hw : e.symm u ∈ W := by simpa [hEq] using hu'
  exact ⟨e.symm u, hw, by simp⟩
end IsMaximalTotallyIsotropic
end QuadraticForm
