-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.RealPhaseFrames.sgUpF_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:54:35.717553+00:00
-- url     : https://prove2.me/submissions/37464ef8-3f15-4a91-b278-dea40d6630a2

import Mathlib
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
import Definitions.hex_09.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormRegularity
import Definitions.hex_75.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealPhaseFrames
import Theorems.hex_c9.hex_e7.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_sgUpF_eq
import Theorems.hex_87.hex_c0.Thm_Formalism_L2_SG_RealObj_FormRegularity_sgUp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.RealPhaseFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.HermitianBlockSpans Formalism.L2.SG.RealObj.RootCoordinateFrames Formalism.L2.SG.Pf.PointMatrixPhases
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.RealPhaseFrames
theorem _root_.solution (U : Formalism.L2.SG.PairVal.MatR D) (ψ : D.host.E →+* ℂ) :
    sgUpF (U.map ψ) = ψ (Formalism.L2.SG.PairVal.sgUp U) := by
  rw [sgUpF_eq, FormRegularity.sgUp_eq, map_sum]
  rfl
end Formalism.L2.SG.RealObj.RealPhaseFrames
