-- Prove2me | solution 2 for GlobalTheory.FrameStep.upUni_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:14:01.823732+00:00
-- url     : https://prove2.me/submissions/038fd730-1b65-4d6d-96c3-fa679354f5f5

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipot
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUpUniMul
import Definitions.hex_57.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovesToDeterminesUnipotentFactorisation
import Theorems.hex_60.hex_46.Thm_Formalism_FourierDecayAlt_P_K_upUni_mul
import Theorems.hex_2c.hex_62.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_upUni_mul
import Theorems.hex_40.hex_02.Thm_GlobalTheory_UpperUnipotentMulFlagMeasures_isUpUni_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrameStep
theorem _root_.solution {N : ℕ} {K : Type} [Field K] {A B : Matrix (Fin N) (Fin N) K} (hA : IsUpUni A)
    (hB : IsUpUni B) : IsUpUni (A * B) := by
  first
  | exact (GlobalTheory.UpperUnipotentMulFlagMeasures.isUpUni_mul hA hB)
  | (intros; exact (GlobalTheory.UpperUnipotentMulFlagMeasures.isUpUni_mul hA hB))
  | (apply GlobalTheory.UpperUnipotentMulFlagMeasures.isUpUni_mul <;> first | assumption | infer_instance)
