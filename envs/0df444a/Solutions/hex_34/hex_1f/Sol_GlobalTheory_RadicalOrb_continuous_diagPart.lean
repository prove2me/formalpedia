-- Prove2me | solution 1 for GlobalTheory.RadicalOrb.continuous_diagPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:07.391968+00:00
-- url     : https://prove2.me/submissions/45a0bb31-f3e1-40d0-8be1-daf6825be210

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_24.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralEqZeroOfNormalisedCosetIntegralsStatement
import Definitions.hex_84.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralGLZeroOfRadicalIntegrals
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.RadicalOrb
variable {k : Type} [Field k] {r : ℕ}
namespace GlobalTheory.RadicalOrb
theorem _root_.solution [TopologicalSpace k] [IsTopologicalRing k] (ε : Matrix (Fin r) (Fin r) k) :
    Continuous (diagPart ε) :=
  (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)).add
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
end GlobalTheory.RadicalOrb
