-- Prove2me | solution 1 for GlobalTheory.FrameProj.baseChangeAt_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:17:02.106387+00:00
-- url     : https://prove2.me/submissions/d74f9762-d649-433c-9d51-997ca46b8335

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Theorems.hex_f6.hex_87.Thm_GlobalTheory_FrameProj_proj_apply
import Theorems.hex_05.hex_d9.Thm_GlobalTheory_FrameProj_projP_apply
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameProj
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)
namespace GlobalTheory.FrameProj
theorem _root_.solution (U : Submodule D.host.E (VS D).V) (x : (VS D).V) :
    baseChange₂ D p (proj U x) = projP Z p U (baseChange₂ D p x) := by
  rw [proj_apply, projP_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [baseChange_smul₂, RingHom.map_mulVec]
  congr 2
  funext j
  change _ = LocFacts₂ Z.M p (baseChange₂ D p x) (baseChange₂ D p (bU U j))
  rw [baseChangeAt_form Z.M p (Z.hcj p)]
  rfl
end GlobalTheory.FrameProj
