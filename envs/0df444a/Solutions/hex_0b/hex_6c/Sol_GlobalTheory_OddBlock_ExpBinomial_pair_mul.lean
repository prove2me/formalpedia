-- Prove2me | solution 1 for GlobalTheory.OddBlock.ExpBinomial.pair_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T07:29:08.732046+00:00
-- url     : https://prove2.me/submissions/95299eb0-4f4a-45cd-892f-c9729fe54b8a

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_7d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LegendreBoundsFactorialMultiIndexCapelliStatement
import Definitions.hex_86.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DetFrobeniusSubPowSupportStatement
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightNonnegExpOfWeightGeInvPrimeSubOneStatement
import Definitions.hex_60.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_BiadditiveInSingleVariables
import Definitions.hex_ba.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FactorialWeightedPairingDetPowProportionalStatement
import Definitions.hex_a7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DeterminantPairingQuotientValuationLowerBoundStatement
import Definitions.hex_f5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdIccMulFactorial
import Definitions.hex_0d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LegendreAndCapelli
import Definitions.hex_42.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RadiiValuationDifferences
import Definitions.hex_ce.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NewtonBoundPosAndNewtonStep
import Definitions.hex_78.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockValueOnRowsEqStatement
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SumEqOfIsHomogeneous
import Theorems.hex_68.hex_8d.Thm_GlobalTheory_OddBlock_ExpBinomial_pair_apply
import Theorems.hex_41.hex_67.Thm_GlobalTheory_OddBlock_ExpBinomial_coeff_homPart
import Theorems.hex_3a.hex_34.Thm_GlobalTheory_OddBlock_ExpBinomial_sum_eq_of_isHomogeneous
import Theorems.hex_72.hex_9f.Thm_GlobalTheory_BlockValue_Lead_prod
import Theorems.hex_bf.hex_76.Thm_GlobalTheory_BlockValue_OnlyIn_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
noncomputable section
open GlobalTheory GlobalTheory.OddBlock GlobalTheory.OddBlock.ExpBinomial
variable {C : Type} [Field C] {κ κ' : Type}
variable [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.OddBlock.ExpBinomial
theorem _root_.solution {F R : MvPolynomial κ C} {d N : ℕ} (hF : F.IsHomogeneous (d + N))
    (hR : R.IsHomogeneous d) (S : MvPowerSeries κ C) :
    pair F ((R : MvPowerSeries κ C) * S) =
      ∑ A ∈ F.support, MvPolynomial.coeff A F * (A.prod fun _ e => (e.factorial : C)) *
        MvPolynomial.coeff A (R * homPart N S) := by
  rw [pair_apply]
  refine Finset.sum_congr rfl fun A hA => ?_
  congr 1
  have hA' := sum_eq_of_isHomogeneous hF (MvPolynomial.mem_support_iff.mp hA)
  rw [MvPowerSeries.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [MvPolynomial.coeff_coe]
  by_cases h : MvPolynomial.coeff x.1 R = 0
  · simp [h]
  · have h1 := sum_eq_of_isHomogeneous hR h
    have h2 : x.1 + x.2 = A := by simpa using hx
    rw [← h2] at hA'
    simp only [Finsupp.add_apply, Finset.sum_add_distrib] at hA'
    rw [coeff_homPart, if_pos (by omega)]
end GlobalTheory.OddBlock.ExpBinomial
