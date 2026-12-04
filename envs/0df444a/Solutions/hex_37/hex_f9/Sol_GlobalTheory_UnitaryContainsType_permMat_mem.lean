-- Prove2me | solution 1 for GlobalTheory.UnitaryContainsType.permMat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:46:45.283273+00:00
-- url     : https://prove2.me/submissions/869585da-294f-4de8-9df1-fcd1ee23ae27

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNorm
import Definitions.hex_5a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitary
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupFiniteDimensionalRepContainsHighestW
import Theorems.hex_f5.hex_36.Thm_GlobalTheory_UnitaryContainsType_permMat_mul
import Theorems.hex_f3.hex_56.Thm_GlobalTheory_UnitaryContainsType_star_permMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.UnitaryContainsType
namespace GlobalTheory.UnitaryContainsType
theorem _root_.solution {n : ℕ} (s : Equiv.Perm (Fin n)) : permMat s ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_permMat, permMat_mul]
end GlobalTheory.UnitaryContainsType
