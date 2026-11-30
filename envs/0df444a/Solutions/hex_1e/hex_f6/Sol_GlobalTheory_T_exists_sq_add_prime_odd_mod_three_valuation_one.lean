-- Prove2me | solution 1 for GlobalTheory.T.exists_sq_add_prime_odd_mod_three_valuation_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:40.819524+00:00
-- url     : https://prove2.me/submissions/44bcd5ee-8675-4605-8e84-d8a0f4deac33

import Mathlib
import Definitions.hex_af.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqAddPrimeOddModThreeValuationOne
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_2d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqAddPrimeOddModThreeValuationOneStatement
import Theorems.hex_98.hex_41.Thm_GlobalTheory_CMModel_exists_sq_add_prime_odd_mod_three_unit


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
theorem _root_.solution : ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → 3 < p → ∃ a N : ℕ, N = a ^ 2 + p ∧ Odd N ∧ N % 3 = 2 ∧ V.valuation (N : ℂ) = 1 := by
  first | exact @GlobalTheory.CMModel.exists_sq_add_prime_odd_mod_three_unit | exact GlobalTheory.CMModel.exists_sq_add_prime_odd_mod_three_unit | (intros; apply GlobalTheory.CMModel.exists_sq_add_prime_odd_mod_three_unit <;> assumption)
end _root_.GlobalTheory.T
