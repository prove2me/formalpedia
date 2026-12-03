-- Prove2me | solution 1 for GlobalTheory.RingIface.alg_mem_kerP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:31:35.768517+00:00
-- url     : https://prove2.me/submissions/11a1f02c-639a-42d6-a72d-9f42e3ecb45b

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_7c.hex_77.Thm_GlobalTheory_RingIface_X_alg_mem_kerP
import Theorems.hex_bc.hex_12.Thm_AlgebraMemThetaKernel_Bridge_alg_mem_kerP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RingIface
open Formalism Reformulated.AutPerF
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.RingIface
theorem _root_.solution {a : Per.Ainf l} (h : Per.θ l a = 0) : algebraMap (Per.Ainf l) (Per.AinfP l) a ∈ Per.kerP l := by
  first | exact @AlgebraMemThetaKernel.Bridge.alg_mem_kerP | exact AlgebraMemThetaKernel.Bridge.alg_mem_kerP .. | (intros; apply AlgebraMemThetaKernel.Bridge.alg_mem_kerP <;> assumption)
end GlobalTheory.RingIface
