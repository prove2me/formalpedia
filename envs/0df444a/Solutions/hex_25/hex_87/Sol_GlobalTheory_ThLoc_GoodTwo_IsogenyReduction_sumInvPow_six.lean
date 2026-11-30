-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.IsogenyReduction.sumInvPow_six
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:23:28.634349+00:00
-- url     : https://prove2.me/submissions/0f8310b5-963b-4b40-a3f5-d33b80767e8e

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_d1.hex_24.Thm_GlobalTheory_ThLoc_GoodTwo_IsogenyReduction_deriv_four

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open GlobalTheory.ThLoc.GoodTwo.IsogenyReduction
namespace GlobalTheory.ThLoc.GoodTwo.IsogenyReduction
theorem _root_.solution (L : PeriodPair) {t : ℂ} (ht : t ∉ L.lattice) :
    L.sumInvPow t 6 = (12 * L.derivWeierstrassP t ^ 2
      + 12 * L.weierstrassP t * (6 * L.weierstrassP t ^ 2 - L.g₂ / 2)) / 120 := by
  have h := L.iteratedDeriv_weierstrassPExcept_self t (n := 4)
  rw [L.weierstrassPExcept_of_notMem t ht] at h
  have h2 : iteratedDeriv 4 L.weierstrassP t = deriv (deriv (deriv L.derivWeierstrassP)) t := by
    rw [show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, L.deriv_weierstrassP]
  rw [h2, deriv_four L ht] at h
  norm_num [Nat.factorial] at h
  rw [h]; ring
end GlobalTheory.ThLoc.GoodTwo.IsogenyReduction
