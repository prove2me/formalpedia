-- Prove2me | solution 1 for GlobalTheory.T.galoisStable_lattice_points_symmetric_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:34:21.520266+00:00
-- url     : https://prove2.me/submissions/46ec0027-f25b-46a9-8c96-f1dc4c6de10c

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStableLatticePointsSymmetricMem
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_1b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStableLatticePointsSymmetricMemStatement
import Theorems.hex_1c.hex_8d.Thm_GlobalTheory_CMModel_stable_sym_mem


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
theorem _root_.solution : ∀ (F : IntermediateField ℚ ℂ) (L : PeriodPair) (ι : Type) [Fintype ι] (T : ι → ℂ), L.g₂ ∈ F → L.g₃ ∈ F → Stable L F T → (∀ i, T i ∉ L.lattice) → (∑ i, L.weierstrassP (T i)) ∈ F ∧ (∑ i, L.derivWeierstrassP (T i) / 2) ∈ F ∧ (∑ i, (3 * L.weierstrassP (T i) ^ 2 + -L.g₂ / 4) / (2 * (L.derivWeierstrassP (T i) / 2))) ∈ F ∧ ((∀ i, 2 * T i ∉ L.lattice) → (∏ i, (L.weierstrassP (T i) - L.weierstrassP (2 * T i))) ∈ F) := by
  first | exact @GlobalTheory.CMModel.stable_sym_mem | exact GlobalTheory.CMModel.stable_sym_mem | (intros; apply GlobalTheory.CMModel.stable_sym_mem <;> assumption)
end _root_.GlobalTheory.T
