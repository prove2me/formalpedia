-- Prove2me | solution 1 for GlobalTheory.RowLaw.GoodPair.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:54:30.477155+00:00
-- url     : https://prove2.me/submissions/092a8c9d-c18f-4290-ab75-909062e67362

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusMemTypicalCurveSet
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GoodCurvesPairingMemMaxIdeal
import Theorems.hex_2f.hex_c2.Thm_GlobalTheory_RowLaw_GoodPair_mm_add
import Theorems.hex_9e.hex_22.Thm_GlobalTheory_RowLaw_GoodPair_mm_neg
import Theorems.hex_7a.hex_28.Thm_GlobalTheory_RowLaw_GoodPair_mm_mul
import Theorems.hex_98.hex_f3.Thm_GlobalTheory_RowLaw_GoodPair_mm_l
import Theorems.hex_ac.hex_d2.Thm_GlobalTheory_RowLaw_GoodPair_ordGe_mono
import Theorems.hex_8b.hex_e3.Thm_GlobalTheory_RowLaw_GoodPair_logInt_low
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_2f.hex_6e.Thm_GlobalTheory_RowLaw_GoodPair_weight_wv
import Theorems.hex_d2.hex_58.Thm_GlobalTheory_RowLaw_GoodPair_logInt_frob
import Theorems.hex_6a.hex_a1.Thm_GlobalTheory_RowLaw_GoodPair_coeff_mul_sep
import Theorems.hex_e7.hex_92.Thm_GlobalTheory_RowLaw_GoodPair_coeff_single_powerSeriesInOneOfTwoVariables
import Theorems.hex_97.hex_3c.Thm_GlobalTheory_RowLaw_GoodPair_coeff_powerSeriesInOneOfTwoVariables_other_ne
import Theorems.hex_49.hex_02.Thm_GlobalTheory_RowLaw_GoodPair_coeff_powerSeriesInOneOfTwoVariables_cases
import Theorems.hex_63.hex_5b.Thm_GlobalTheory_RowLaw_GoodPair_ee_left
import Theorems.hex_af.hex_e6.Thm_GlobalTheory_RowLaw_GoodPair_ee_right
import Theorems.hex_d8.hex_15.Thm_GlobalTheory_RowLaw_GoodPair_constantCoeff_powerSeriesInOneOfTwoVariables
import Theorems.hex_03.hex_3f.Thm_GlobalTheory_RowLaw_GoodPair_integral_powerSeriesInOneOfTwoVariables
import Theorems.hex_f3.hex_c4.Thm_GlobalTheory_RowLaw_GoodPair_powerSeriesInOneOfTwoVariables_mem_weightedOrderGe
import Theorems.hex_cd.hex_bf.Thm_GlobalTheory_RowLaw_GoodPair_subst_powerSeriesInOneOfTwoVariables_alongCurve
import Theorems.hex_ac.hex_8a.Thm_GlobalTheory_RowLaw_GoodPair_rescale_other_powerSeriesInOneOfTwoVariables
import Theorems.hex_bd.hex_d2.Thm_GlobalTheory_RowLaw_GoodPair_coeff_trace
import Theorems.hex_d3.hex_b5.Thm_GlobalTheory_RowLaw_GoodPair_trace_ord
import Theorems.hex_06.hex_da.Thm_P2M_GlobalTheory_RowLaw_GoodPair_trace_ord__ef7abcbcab3e
import Theorems.hex_76.hex_44.Thm_GlobalTheory_RowLaw_GoodPair_hAt_ord_left
import Theorems.hex_6b.hex_d4.Thm_GlobalTheory_RowLaw_GoodPair_hAt_lin
import Theorems.hex_81.hex_66.Thm_GlobalTheory_RowLaw_GoodPair_hAt_ord_lg
import Theorems.hex_a2.hex_89.Thm_GlobalTheory_RowLaw_GoodPair_exists_trace
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0a.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_VF_l_ne_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_28.hex_36.Thm_GlobalTheory_RowLaw_AddCurve_lg_const
import Theorems.hex_4f.hex_85.Thm_GlobalTheory_RowLaw_CvEnd_hAt_ord
import Theorems.hex_62.hex_97.Thm_GlobalTheory_RowLaw_CvEnd_lg_const
import Theorems.hex_f8.hex_76.Thm_GlobalTheory_RowLaw_CvGroup_lg_const
import Theorems.hex_f0.hex_98.Thm_GlobalTheory_RowLaw_FrobCurve_ge_zero_of_pow_eq_one
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd GlobalTheory.RowVal MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GoodPair
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}
namespace GlobalTheory.RowLaw.GoodPair
theorem _root_.solution (H : RLaw X V) {γ γ' : κ → PowerSeries C} (hγ : IsCv V γ) (hγ' : IsCv V γ')
    (hA : ∀ i n, V.l ∣ n → n < V.l * V.l → PowerSeries.coeff n (alongCv γ (X.lg i)) = 0)
    (hB : ∀ i n, V.l ∣ n → n < V.l * V.l → PowerSeries.coeff n (alongCv γ' (X.lg i)) = 0)
    (hM : V.MM ((V.l : C) * ∑ j, ((V.l : C) * PowerSeries.coeff (V.l * V.l) (alongCv γ (X.lg j))) *
      PowerSeries.coeff V.l (alongCv γ' (dz j X.h)))) :
    V.MM ((V.l : C) * ∑ j, PowerSeries.coeff 1 (alongCv γ' (X.lg j)) *
      PowerSeries.coeff V.l (alongCv γ (dz j X.h))) := by
  haveI := H.charZero
  haveI := H.closed
  have hl := V.l_prime
  have hl2 := hl.two_le
  have hll : V.l + 1 ≤ V.l * V.l := by nlinarith
  haveI : NeZero (V.l : C) := ⟨VF.l_ne_zero⟩
  haveI : NeZero V.l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C V.l
  have hζi : V.Ge 0 ζ := FrobCurve.ge_zero_of_pow_eq_one V hl.pos hζ.pow_eq_one
  have hγ0 := fun i => (hγ i).1
  have hγ0' := fun i => (hγ' i).1
  set a : κ → MvPowerSeries (Fin 2) C := fun i => em1 0 (γ i) with hadef
  set b : κ → MvPowerSeries (Fin 2) C := fun i => em1 1 (γ' i) with hbdef
  have ha : ∀ i, constantCoeff (a i) = 0 := fun i => constantCoeff_powerSeriesInOneOfTwoVariables 0 (hγ0 i)
  have hb : ∀ i, constantCoeff (b i) = 0 := fun i => constantCoeff_powerSeriesInOneOfTwoVariables 1 (hγ0' i)
  have hai : ∀ i, IntS V (a i) := fun i => integral_powerSeriesInOneOfTwoVariables 0 (hγ i).2
  have hbi : ∀ i, IntS V (b i) := fun i => integral_powerSeriesInOneOfTwoVariables 1 (hγ' i).2
  have hao : ∀ i, a i ∈ ordGe C (wv 0) 1 := fun i => powerSeriesInOneOfTwoVariables_mem_weightedOrderGe 0 (hγ0 i)
  have hbo : ∀ i, b i ∈ ordGe C (wv 1) 1 := fun i => powerSeriesInOneOfTwoVariables_mem_weightedOrderGe 1 (hγ0' i)
  have hsa : ∀ F, subst a F = em1 0 (alongCv γ F) := subst_powerSeriesInOneOfTwoVariables_alongCurve 0 hγ0
  have hsb : ∀ F, subst b F = em1 1 (alongCv γ' F) := subst_powerSeriesInOneOfTwoVariables_alongCurve 1 hγ0'
  have hB0 := hAt_ord_left H ha hb hao
  have hB1 := hAt_ord H ha hb hbo
  have hord : ∀ (k : Fin 2) (f : PowerSeries C), (∀ n, V.l ∣ n → n < V.l * V.l → PowerSeries.coeff n f = 0) →
      ∑ j ∈ Finset.range V.l, rescale (sc k (ζ ^ j)) (em1 k f) ∈ ordGe C (wv k) (V.l * V.l) := by
    intro k f hf e he
    rw [weight_wv] at he
    rw [coeff_trace hl hζ]
    split_ifs with hd
    · rcases coeff_powerSeriesInOneOfTwoVariables_cases k f e with h | h
      · rw [h, mul_zero]
      · rw [h, hf _ hd he, mul_zero]
    · rfl

  obtain ⟨S', hS0', hSl', -, hSh'⟩ := exists_trace H hζi 1 V.l hb ha hbi hai fun z i => rescale_other_powerSeriesInOneOfTwoVariables (by decide) z _
  have hS'o : hAt X a S' ∈ ordGe C (wv 1) (V.l * V.l) :=
    hAt_ord_lg H ha hS0' fun i => by rw [hSl', hsb]; exact hord 1 _ (hB i)
  have g21 : V.Ge 0 ((V.l : C) * coeff (ee (V.l * V.l) V.l) (hAt X a b)) := by
    have := logInt_low hSh' (Submodule.sub_mem _ (trace_ord hl hζ 1 hB1) (ordGe_mono (by omega) hS'o))
      (ee (V.l * V.l) V.l) (by rw [weight_wv, ee_one]; omega)
    rwa [map_sub, coeff_trace hl hζ, if_pos (by simp), hS'o _ (by rw [weight_wv, ee_one]; omega), sub_zero] at this

  obtain ⟨S, hS0, hSl, hSh, -⟩ := exists_trace H hζi 0 V.l ha hb hai hbi fun z i => rescale_other_powerSeriesInOneOfTwoVariables (by decide) z _
  have hSlo : ∀ i, subst S (X.lg i) ∈ ordGe C (wv 0) (V.l * V.l) := fun i => by
    rw [hSl, hsa]; exact hord 0 _ (hA i)
  have hSo : hAt X b S ∈ ordGe C (wv 0) (V.l * V.l) := hAt_ord_lg H hb hS0 hSlo
  have hG : coeff (ee (V.l * V.l) V.l) (hAt X b S) =
      ∑ j, ((V.l : C) * PowerSeries.coeff (V.l * V.l) (alongCv γ (X.lg j))) *
        PowerSeries.coeff V.l (alongCv γ' (dz j X.h)) := by
    have := hAt_lin H hb hS0 hSlo (ee (V.l * V.l) V.l) (by rw [weight_wv, ee_zero]; omega)
    rw [map_sub, sub_eq_zero, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hSl, hsa, hsb, coeff_mul_sep _ (fun e he => coeff_powerSeriesInOneOfTwoVariables_other_ne (by decide) _ e he), coeff_trace hl hζ,
      if_pos (by simp), ee_left, ee_right, coeff_single_powerSeriesInOneOfTwoVariables, coeff_single_powerSeriesInOneOfTwoVariables]
    intro e he
    rw [coeff_trace hl hζ, coeff_powerSeriesInOneOfTwoVariables_other_ne (by decide) _ e he]
    simp
  have hc : coeff (ee V.l 1) (hAt X a b) = ∑ j, PowerSeries.coeff 1 (alongCv γ' (X.lg j)) *
      PowerSeries.coeff V.l (alongCv γ (dz j X.h)) := by
    have := hAt_lin H (w := wv 1) (m := 1) ha hb
      (fun i => by rw [hsb]; exact powerSeriesInOneOfTwoVariables_mem_weightedOrderGe 1 (constantCoeff_subst_zero (τ := Unit) hγ0' (lg_const H i)))
      (ee V.l 1) (by rw [weight_wv, ee_one]; omega)
    rw [map_sub, sub_eq_zero, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsa, hsb, mul_comm, coeff_mul_sep (fun e he => coeff_powerSeriesInOneOfTwoVariables_other_ne (by decide) _ e he)
      (fun e he => coeff_powerSeriesInOneOfTwoVariables_other_ne (by decide) _ e he), ee_left, ee_right, coeff_single_powerSeriesInOneOfTwoVariables, coeff_single_powerSeriesInOneOfTwoVariables, mul_comm]
  have key := logInt_frob (p := V.l) hSh
    (Submodule.sub_mem _ (trace_ord hl hζ 0 hB0) (ordGe_mono (by omega) hSo))
    (Submodule.sub_mem _ (trace_ord' hl hζ 0 hB1) (hAt_ord_left H hb hS0 hbo)) (by
      rw [map_sub, coeff_trace hl hζ, if_pos (by simp), hG, mul_sub, sub_eq_add_neg]
      exact mm_add (mm_mul mm_l g21) (mm_neg hM))
  rwa [map_sub, coeff_trace hl hζ, if_pos (by simp), hSo _ (by rw [weight_wv, ee_zero]; omega), sub_zero, hc] at key
end GlobalTheory.RowLaw.GoodPair
