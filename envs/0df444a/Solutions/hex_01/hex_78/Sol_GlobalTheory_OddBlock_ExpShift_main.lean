-- Prove2me | solution 1 for GlobalTheory.OddBlock.ExpShift.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:19:32.756781+00:00
-- url     : https://prove2.me/submissions/2f6f011c-9d50-4deb-ae77-b1f132db0394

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
import Theorems.hex_b6.hex_d5.Thm_GlobalTheory_OddBlock_ExpShift_form_eq_sum
import Theorems.hex_86.hex_6d.Thm_GlobalTheory_OddBlock_ExpShift_coeff_slice
import Theorems.hex_0d.hex_ad.Thm_GlobalTheory_OddBlock_ExpShift_slice_add
import Theorems.hex_bc.hex_f8.Thm_GlobalTheory_OddBlock_ExpShift_slice_zero_X_inr_mul
import Theorems.hex_61.hex_a5.Thm_GlobalTheory_OddBlock_ExpShift_pair_eq_mixed
import Theorems.hex_c7.hex_c5.Thm_GlobalTheory_OddBlock_ExpShift_exp_eq_one_add
import Theorems.hex_ce.hex_f8.Thm_Formalism_G_LogCR_pderiv_psubst
import Theorems.hex_72.hex_9f.Thm_GlobalTheory_BlockValue_Lead_prod
import Theorems.hex_1d.hex_77.Thm_GlobalTheory_BlockValue_OnlyIn_exp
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
open GlobalTheory GlobalTheory.OddBlock GlobalTheory.OddBlock.ExpShift
namespace GlobalTheory.OddBlock.ExpShift
theorem _root_.solution :
  (∀ (C : Type) [Field C] [CharZero C] (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (ζ : κ' → MvPolynomial κ C) (F : MvPolynomial κ C) (G : MvPolynomial κ' C) (g : MvPowerSeries (κ ⊕ κ') C),
    (∑ A ∈ ((MvPolynomial.rename Sum.inl F * MvPolynomial.rename Sum.inr G : MvPolynomial (κ ⊕ κ') C)).support, MvPolynomial.coeff A ((MvPolynomial.rename Sum.inl F * MvPolynomial.rename Sum.inr G : MvPolynomial (κ ⊕ κ') C)) * (A.prod fun _ e => (e.factorial : C)) * MvPowerSeries.coeff A (PowerSeries.subst (((∑ j, MvPolynomial.rename Sum.inl (ζ j) * MvPolynomial.X (Sum.inr j) : MvPolynomial (κ ⊕ κ') C) : MvPowerSeries (κ ⊕ κ') C)) (PowerSeries.exp C) * g)) =
    ∑ m ∈ (MvPolynomial.aeval (fun j => (MvPolynomial.rename Sum.inl (ζ j) + MvPolynomial.X (Sum.inr j) : MvPolynomial (κ ⊕ κ') C)) G).support, MvPolynomial.coeff m (MvPolynomial.aeval (fun j => (MvPolynomial.rename Sum.inl (ζ j) + MvPolynomial.X (Sum.inr j) : MvPolynomial (κ ⊕ κ') C)) G) * ((Finsupp.sumFinsuppEquivProdFinsupp m).2.prod fun _ e => (e.factorial : C)) *
      (∑ A ∈ (F).support, MvPolynomial.coeff A (F) * (A.prod fun _ e => (e.factorial : C)) * MvPowerSeries.coeff A (MvPowerSeries.monomial (Finsupp.sumFinsuppEquivProdFinsupp m).1 (1 : C) * (show MvPowerSeries κ C from fun A' => MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (A', (Finsupp.sumFinsuppEquivProdFinsupp m).2)) g)))) := by
  intro C _ _ κ κ' _ _ _ _ ζ F G g
  set q : MvPolynomial (κ ⊕ κ') C :=
    ∑ j, MvPolynomial.rename Sum.inl (ζ j) * MvPolynomial.X (Sum.inr j) with hq
  have hq0 : MvPowerSeries.constantCoeff (q : MvPowerSeries (κ ⊕ κ') C) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hq]
    simp
  have key := pair_eq_mixed ζ F (PowerSeries.subst (q : MvPowerSeries (κ ⊕ κ') C) (PowerSeries.exp C))
    (fun g => by
      obtain ⟨Y, hY⟩ := exp_eq_one_add _ hq0
      have hs : ∀ s : Finset κ', slice 0 (((∑ j ∈ s, MvPolynomial.rename Sum.inl (ζ j) *
          MvPolynomial.X (Sum.inr j) : MvPolynomial (κ ⊕ κ') C) : MvPowerSeries (κ ⊕ κ') C) * (Y * g)) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => ext A; simp [coeff_slice]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, MvPolynomial.coe_add, add_mul, slice_add, ih, add_zero,
            mul_comm _ (MvPolynomial.X _), MvPolynomial.coe_mul, MvPolynomial.coe_X, mul_assoc,
            slice_zero_X_inr_mul]
      rw [hY, add_mul, one_mul, slice_add, mul_assoc, hq, hs, add_zero])
    (fun j => by
      rw [Formalism.G.LogCR.pderiv_psubst hq0, PowerSeries.derivative_exp, MvPowerSeries.pderiv_coe]
      congr 2
      have hz : ∀ i, MvPolynomial.pderiv (Sum.inr j : κ ⊕ κ') (MvPolynomial.rename Sum.inl (ζ i)) = 0 :=
        fun i => MvPolynomial.pderiv_eq_zero_of_notMem_vars fun h => by
          obtain ⟨x, -, hx⟩ := MvPolynomial.mem_vars_rename _ _ h
          exact absurd hx (by simp)
      simp [hq, hz, MvPolynomial.pderiv_X, Pi.single_apply]) G g
  simp only [pair, mixed, form_eq_sum, fact] at key
  simp only [mul_assoc]
  exact key
end GlobalTheory.OddBlock.ExpShift
