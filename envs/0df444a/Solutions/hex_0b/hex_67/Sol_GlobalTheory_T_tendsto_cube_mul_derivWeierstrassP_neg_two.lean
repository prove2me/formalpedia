-- Prove2me | solution 1 for GlobalTheory.T.tendsto_cube_mul_derivWeierstrassP_neg_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:16:46.422289+00:00
-- url     : https://prove2.me/submissions/58e4e34f-234b-4fe6-8209-bdb4a63f8b58

import Mathlib
import Definitions.hex_ec.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoCubeMulDerivWeierstrassPNegTwo
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_58.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoCubeMulDerivWeierstrassPNegTwoStatement
import Theorems.hex_e7.hex_9c.Thm_GlobalTheory_CMModel_tendsto_cube_mul_derivWeierstrassP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : PeriodPair), Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassP z) (𝓝[≠] 0) (𝓝 (-2)) := by
  first | exact @GlobalTheory.CMModel.tendsto_cube_mul_derivWeierstrassP | exact GlobalTheory.CMModel.tendsto_cube_mul_derivWeierstrassP | (intros; apply GlobalTheory.CMModel.tendsto_cube_mul_derivWeierstrassP <;> assumption)
end _root_.GlobalTheory.T
