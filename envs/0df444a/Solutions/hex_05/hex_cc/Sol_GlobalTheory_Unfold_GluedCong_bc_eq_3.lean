-- Prove2me | solution 3 for GlobalTheory.Unfold.GluedCong.bc_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T01:19:19.159128+00:00
-- url     : https://prove2.me/submissions/6cfae10a-9fff-49aa-aa4b-7349c5212829

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_be.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalUnitriangularOfLocalCongruence
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitAndSmulCompletedLatticeLeAtLevelPrimeStatement
import Definitions.hex_b5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFlagFrameVectorMemRowLatticeStatement
import Definitions.hex_d2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalAdaptedIsometryFrameUpperTriangularExpansioStatement
import Definitions.hex_cf.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameScaleIsUnitAtPrimeOverLevelStatement
import Definitions.hex_ae.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermFamiliesCongrModUnitriangularStatement
import Definitions.hex_0f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedFrameCongruentUnitriangularAtPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.GluedCong
theorem solution (D : D7) (Z : LocDat D) (p : PlF D) (v : (VS D).V) :
    (GlobalTheory.HL.placesOf Z).bc p ((VS D).frame.equivFun v) = baseChange₂ D p v := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold GlobalTheory.HL.placesOf; try unfold frame.equivFun; first | rfl | ring | abel | norm_num | simp_all | grind)
