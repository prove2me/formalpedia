-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.piIso_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:24:58.785159+00:00
-- url     : https://prove2.me/submissions/a6f5d964-0248-4dbf-af17-33f3cda71f46

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Theorems.hex_48.hex_9d.Thm_Formalism_L2_SG_RealObj_InfCut_sinfU_inv
import Theorems.hex_67.hex_a1.Thm_Formalism_L2_SG_RealObj_InfCut_piIso_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.InfCut
theorem _root_.solution (u : D.what₂.Word) (s : X.B.I.Ginf) (hs : s ∈ X.SinfU u) :
    ((piIso X u s hs).symm.toContinuousLinearEquiv : X.Vpi u →L[ℂ] X.Vpi u) = X.piU u s⁻¹ := by
  ext x
  show (piIso X u s hs).symm x = X.piU u s⁻¹ x
  rw [LinearIsometryEquiv.symm_apply_eq, piIso_apply, ← ContinuousLinearMap.mul_apply,
    ← (X.piU_rep u).2.1 s hs s⁻¹ (sinfU_inv X u hs), mul_inv_cancel, (X.piU_rep u).1,
    ContinuousLinearMap.one_apply]
end Formalism.L2.SG.RealObj.InfCut
