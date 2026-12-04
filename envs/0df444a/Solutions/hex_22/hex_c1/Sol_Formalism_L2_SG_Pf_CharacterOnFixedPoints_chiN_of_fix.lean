-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CharacterOnFixedPoints.chiN_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:15:37.991563+00:00
-- url     : https://prove2.me/submissions/f7feedd9-d7c9-4a1e-b46d-cc20dc21877f

import Mathlib
import Definitions.hex_76.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNHomPf
import Definitions.hex_6c.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_CharacterFixedPoints
import Theorems.hex_da.hex_8e.Thm_Formalism_L2_SG_Pf_ChiNHomPf_gB_ne_zero
import Theorems.hex_a6.hex_70.Thm_Formalism_L2_SG_Pf_ChiNHomPf_hfe
import Theorems.hex_8e.hex_b3.Thm_Formalism_L2_SG_Pf_ChiNHomPf_hfz
import Theorems.hex_55.hex_25.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sum
import Theorems.hex_c6.hex_46.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Qs
import Theorems.hex_29.hex_52.Thm_Formalism_L2_SG_Pf_unitaryCongruence_nxt_Z
import Theorems.hex_5e.hex_04.Thm_Formalism_L2_SG_Pf_unitaryCongruence_psi_Z


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CharacterOnFixedPoints
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.CharacterOnFixedPoints
theorem _root_.solution {κ : X.B.I.Gf} (h : ∀ a, (X.B.I.fmat κ - 1) *ᵥ nxt X.e0 X.z0 a ∈ mL X.B.I X.B.g) :
    chiN X κ = 1 := by
  unfold chiN
  refine psi_Z X.B.I X.B.g X.psiEf_add X.psiEf_int (Formalism.L2.SG.Pf.ChiNHomPf.gB_ne_zero X) ?_
  refine Z_sum X.B.I X.B.g _ _ fun a _ => ?_
  have hf0 : X.f0 a ∈ X.B.I.Lf := (X.vectorsInLattice.1 a).2
  have e : X.B.I.fmat κ *ᵥ nxt X.e0 X.z0 a = nxt X.e0 X.z0 a + (X.B.I.fmat κ - 1) *ᵥ nxt X.e0 X.z0 a := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [e, hA_add_right]
  exact Z_add X.B.I X.B.g
    (nxt_Z X.B.I X.B.g X.e0 X.f0 X.z0 (Formalism.L2.SG.Pf.ChiNHomPf.hfe X) (Formalism.L2.SG.Pf.ChiNHomPf.hfz X) a)
    (mL_Qs X.B.I X.B.g hf0 (h a))
end Formalism.L2.SG.Pf.CharacterOnFixedPoints
