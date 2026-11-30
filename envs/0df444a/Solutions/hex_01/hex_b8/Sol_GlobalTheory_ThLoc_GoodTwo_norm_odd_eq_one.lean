-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.norm_odd_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:41:15.220178+00:00
-- url     : https://prove2.me/submissions/ba285e0b-ab90-4581-9a5d-be46f307fcb9

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_61.hex_a5.Thm_GlobalTheory_ThLoc_GoodTwo_norm_two_lt_one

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
open Formalism.L2.Th1.CM (omegaK)
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution (n : ℤ) (hn : Odd n) : ‖(n : ℂ_[2])‖ = 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : ‖(2 : ℂ_[2]) * (k : ℂ_[2])‖ < 1 := by
    rw [norm_mul]
    calc ‖(2 : ℂ_[2])‖ * ‖(k : ℂ_[2])‖ ≤ ‖(2 : ℂ_[2])‖ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_intCast_le_one ℂ_[2] k) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact norm_two_lt_one
  have e : ((2 * k + 1 : ℤ) : ℂ_[2]) = 2 * (k : ℂ_[2]) + 1 := by push_cast; ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hk.ne)]
  rw [norm_one]; exact max_eq_right hk.le
end GlobalTheory.ThLoc.GoodTwo
