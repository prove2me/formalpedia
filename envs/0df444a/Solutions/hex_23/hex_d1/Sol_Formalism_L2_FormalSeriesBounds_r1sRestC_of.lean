-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.r1sRestC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:57:02.454241+00:00
-- url     : https://prove2.me/submissions/d4c5fdaa-2dca-48a9-9f6b-ff458dde2d9c

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_39.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AlongCvSmul
import Theorems.hex_87.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_ee_00
import Theorems.hex_33.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_ee_ne
import Theorems.hex_9a.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_smul_ee
import Theorems.hex_74.hex_69.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_kmul
import Theorems.hex_56.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_jmul
import Theorems.hex_2f.hex_d9.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_mvExp_rs
import Theorems.hex_48.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_alongCv_rc
import Theorems.hex_41.hex_d2.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_alongCv_pw
import Theorems.hex_b2.hex_1d.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_rc_cc
import Theorems.hex_0d.hex_b4.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_pw_low
import Theorems.hex_4e.hex_6d.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_pw_lead
import Theorems.hex_09.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_sg_smul
import Theorems.hex_3b.hex_57.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_alongCv_smul
import Theorems.hex_0a.hex_50.Thm_Formalism_BaseCaseIdentities_HasWtG_pow
import Theorems.hex_bc.hex_94.Thm_Formalism_BaseCaseIdentities_HasWt_add
import Theorems.hex_70.hex_f1.Thm_Formalism_BaseCaseIdentities_HasWt_pow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_cd.hex_14.Thm_Formalism_L2_FormalSeriesBounds_Agr_add
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_6d.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_EqOn_pow
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_35.hex_df.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_add
import Theorems.hex_a6.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_neg
import Theorems.hex_2d.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_sub
import Theorems.hex_8e.hex_02.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_ge_of_mm
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_35.hex_74.Thm_Formalism_L2_FormalSeriesBounds_VP_exp_add
import Theorems.hex_19.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_ValuationNonnegativity_mm_add
import Theorems.hex_49.hex_b8.Thm_Formalism_L2_FormalSeriesBounds_ValuationNonnegativity_mm_neg
import Theorems.hex_15.hex_a5.Thm_Formalism_L2_FormalSeriesBounds_ValuationNonnegativity_mm_sub
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_1d.hex_34.Thm_Formalism_UnitaryBoundIntegral_ubint_mvExp_sum
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open SelfConjCharts MaximalIdealCongruence MvPowerSeries
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hFr : PowerSeriesFrobeniusCongruence) (hRo : RootsOfUnityProductCongruence) (hEx : ExpLowOrderTruncation) (hHL : GaugeLeadingTermLinear) (hHR : GaugeRescalingSymmetry)
    (hHI : IntegralUnitFamilies) (hGe : GenericPointUnitCongruence) : MixedCoefficientClosed := by
  intro C _ _ V d I _ κ _ X hb hBi ζ hζ γ δ z ε hγ hδ hz hε hrel hrel' hmm
  have hl2 := V.l_prime.two_le
  have hl0 : 0 < V.l := by omega
  have hll : 0 < V.l ^ 2 := by positivity
  have hζ1 := hζ.pow_eq_one
  have cγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0 := fun i => (hγ i).1
  have cδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0 := fun i => (hδ i).1
  have cz : ∀ i, PowerSeries.constantCoeff (z i) = 0 := fun i => (hz i).1
  have cε : ∀ i, PowerSeries.constantCoeff (ε i) = 0 := fun i => (hε i).1
  have low1 : ∀ c : κ → PowerSeries C, (∀ i, PowerSeries.constantCoeff (c i) = 0) →
      ∀ i j, j < 1 → PowerSeries.coeff j (c i) = 0 := by
    intro c hc i j hj
    obtain rfl : j = 0 := by omega
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc i]
  have cX : ∀ i, PowerSeries.constantCoeff (pw (V.l ^ 2) δ i) = 0 := fun i => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact pw_low cδ hll i 0 hll
  have cZ : ∀ i, PowerSeries.constantCoeff (pw V.l ε i) = 0 := fun i => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact pw_low cε hl0 i 0 hl0
  have HL := hHL C d I κ X hb.axis1
  set aC : (κ → PowerSeries C) → MvPowerSeries (Fin 2) C := fun c =>
    ∑ k ∈ Finset.range V.l, HH X (rc (ζ ^ k) γ) c - HH X (pw (V.l ^ 2) δ) c with haC
  set bC : (κ → PowerSeries C) → MvPowerSeries (Fin 2) C := fun c =>
    ∑ k ∈ Finset.range V.l, HH X c (rc (ζ ^ k) z) - HH X c (pw V.l ε) with hbC

  have aK : ∀ (c : κ → PowerSeries C) (m : ℕ), 1 ≤ m → (∀ i j, j < m → PowerSeries.coeff j (c i) = 0) →
      (∀ n j, j < m → coeff (ee n j) (aC c) = 0) ∧
        ∀ n, coeff (ee n m) (aC c) = PowerSeries.coeff n (phi X V.l ζ γ δ fun i => PowerSeries.coeff m (c i)) := by
    intro c m hm hc
    constructor
    · intro n j hj
      simp only [haC, map_sub, map_sum]
      rw [(HL _ c cX m hm hc).1 n j hj, Finset.sum_eq_zero fun k _ => (HL _ c (rc_cc cγ _) m hm hc).1 n j hj, sub_zero]
    · intro n
      simp only [haC, map_sub, map_sum]
      rw [(HL _ c cX m hm hc).2 n, Finset.sum_congr rfl fun k _ => (HL _ c (rc_cc cγ (ζ ^ k)) m hm hc).2 n]
      unfold phi
      simp only [map_sub, map_sum, alongCv_rc cγ, alongCv_pw cδ hll, Finset.sum_neg_distrib]
      ring

  have bK : ∀ x : κ → PowerSeries C, (∀ i, PowerSeries.constantCoeff (x i) = 0) →
      (∀ n, coeff (ee n 0) (bC x) = 0) ∧ ∀ n, coeff (ee n 1) (bC x) = 0 := by
    intro x hx
    constructor
    · intro n
      simp only [hbC, map_sub, map_sum]
      rw [(HL x _ hx 1 le_rfl (low1 _ cZ)).1 n 0 one_pos,
        Finset.sum_eq_zero fun k _ => (HL x _ hx 1 le_rfl (low1 _ (rc_cc cz (ζ ^ k)))).1 n 0 one_pos, sub_zero]
    · intro n
      simp only [hbC, map_sub, map_sum]
      rw [(HL x _ hx V.l hl0 (pw_low cε hl0)).1 n 1 (by omega),
        Finset.sum_congr rfl fun k _ => (HL x _ hx 1 le_rfl (low1 _ (rc_cc cz (ζ ^ k)))).2 n, sub_zero]
      have e : ∀ k, (fun i => PowerSeries.coeff 1 (rc (ζ ^ k) z i)) = fun i => ζ ^ k * PowerSeries.coeff 1 (z i) := by
        intro k
        funext i
        unfold rc
        rw [PowerSeries.coeff_rescale, pow_one]
      simp only [e, sg_smul, alongCv_smul hx, PowerSeries.coeff_smul, smul_eq_mul]
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hζ.geom_sum_eq_zero (by omega), zero_mul, neg_zero]
  have ccOf : ∀ F : MvPowerSeries (Fin 2) C, coeff (ee 0 0) F = 0 → constantCoeff F = 0 := by
    intro F h
    rwa [ee_00, coeff_zero_eq_constantCoeff_apply] at h
  have cca : ∀ c : κ → PowerSeries C, (∀ i, PowerSeries.constantCoeff (c i) = 0) → constantCoeff (aC c) = 0 :=
    fun c hc => ccOf _ ((aK c 1 le_rfl (low1 c hc)).1 0 0 one_pos)
  have ccb : ∀ c : κ → PowerSeries C, (∀ i, PowerSeries.constantCoeff (c i) = 0) → constantCoeff (bC c) = 0 :=
    fun c hc => ccOf _ ((bK c hc).1 0)

  have hid : bC (pw (V.l ^ 2) δ) + ∑ k ∈ Finset.range V.l, aC (rc (ζ ^ k) z) =
      aC (pw V.l ε) + ∑ k ∈ Finset.range V.l, bC (rc (ζ ^ k) γ) := by
    simp only [haC, hbC, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    ring
  have hE : mvExp (bC (pw (V.l ^ 2) δ)) * ∏ k ∈ Finset.range V.l, mvExp (aC (rc (ζ ^ k) z)) =
      mvExp (aC (pw V.l ε)) * ∏ k ∈ Finset.range V.l, mvExp (bC (rc (ζ ^ k) γ)) := by
    rw [← Formalism.UnitaryBoundIntegral.ubint_mvExp_sum _ _ (fun k _ => cca _ (rc_cc cz _)),
      ← Formalism.UnitaryBoundIntegral.ubint_mvExp_sum _ _ (fun k _ => ccb _ (rc_cc cγ _)),
      ← VP.exp_add (ccb _ cX) (by rw [map_sum]; exact Finset.sum_eq_zero fun k _ => cca _ (rc_cc cz _)),
      ← VP.exp_add (cca _ cZ) (by rw [map_sum]; exact Finset.sum_eq_zero fun k _ => ccb _ (rc_cc cγ _)), hid]
  have ars : ∀ c : C, aC (rc c z) = rs 1 c (aC z) := by
    intro c
    simp only [haC, map_sub, map_sum]
    rw [(hHR C d I κ X _ z cX cz c).2, Finset.sum_congr rfl fun k _ => (hHR C d I κ X _ z (rc_cc cγ (ζ ^ k)) cz c).2]
  have brs : ∀ c : C, bC (rc c γ) = rs 0 c (bC γ) := by
    intro c
    simp only [hbC, map_sub, map_sum]
    rw [(hHR C d I κ X γ _ cγ cZ c).1, Finset.sum_congr rfl fun k _ => (hHR C d I κ X γ _ cγ (rc_cc cz (ζ ^ k)) c).1]
  set Aa := mvExp (aC z) with hAa
  set Bb := mvExp (bC γ) with hBb
  set A1 := mvExp (bC (pw (V.l ^ 2) δ)) with hA1
  set A2 := mvExp (aC (pw V.l ε)) with hA2
  set B1 := ∏ k ∈ Finset.range V.l, rs 1 (ζ ^ k) Aa with hB1
  set B2 := ∏ k ∈ Finset.range V.l, rs 0 (ζ ^ k) Bb with hB2
  have hE' : A1 * B1 = A2 * B2 := by
    have e1 : ∏ k ∈ Finset.range V.l, mvExp (aC (rc (ζ ^ k) z)) = B1 :=
      Finset.prod_congr rfl fun k _ => by rw [ars, mvExp_rs]
    have e2 : ∏ k ∈ Finset.range V.l, mvExp (bC (rc (ζ ^ k) γ)) = B2 :=
      Finset.prod_congr rfl fun k _ => by rw [brs, mvExp_rs]
    rw [← e1, ← e2]
    exact hE
  have iAa : IntS V Aa := (hHI C V d I κ X hb hBi ζ hζ1 (V.l ^ 2) hll γ δ z hγ hδ hz hrel).1
  have iBb : IntS V Bb := (hHI C V d I κ X hb hBi ζ hζ1 V.l hl0 z ε γ hz hε hγ hrel').2
  have rB1 := hRo C V ζ hζ1 1 Aa iAa
  have rB2 := hRo C V ζ hζ1 0 Bb iBb
  have iB1 : IntS V B1 := by
    intro μ
    have := (ge_of_mm (rB1 μ)).add (IntS.pow iAa V.l μ)
    rwa [← map_add, sub_add_cancel] at this
  have hμ0 : V.l • ee V.l 1 = ee (V.l ^ 2) V.l := by rw [smul_ee, mul_one, sq]
  have one0 : ∀ i j : ℕ, j ≠ 0 → coeff (ee i j) (1 : MvPowerSeries (Fin 2) C) = 0 := by
    intro i j hj
    rw [MvPowerSeries.coeff_one, if_neg (ee_ne hj)]

  have cAa : coeff (ee V.l 1) Aa = PowerSeries.coeff V.l (phi X V.l ζ γ δ fun i => PowerSeries.coeff 1 (z i)) := by
    rw [hAa, hEx C (aC z) 1 le_rfl (aK z 1 le_rfl (low1 z cz)).1 V.l 1 (by omega), one0 _ _ one_ne_zero, zero_add,
      (aK z 1 le_rfl (low1 z cz)).2]
  have lowerFactorEntryConstant : V.MM (coeff (ee (V.l ^ 2) V.l) B1 -
      PowerSeries.coeff V.l (phi X V.l ζ γ δ fun i => PowerSeries.coeff 1 (z i)) ^ V.l) := by
    have h1 := rB1 (ee (V.l ^ 2) V.l)
    have h2 := hFr C V (Fin 2) Aa iAa (ee V.l 1)
    rw [hμ0, cAa] at h2
    have := mm_add h1 h2
    rwa [map_sub, sub_add_sub_cancel] at this

  have cBb : coeff (ee V.l 1) Bb = 0 := by
    rw [hBb, hEx C (bC γ) 1 le_rfl (fun i j hj => by
      obtain rfl : j = 0 := by omega
      exact (bK γ cγ).1 i) V.l 1 (by omega), one0 _ _ one_ne_zero, zero_add, (bK γ cγ).2]
  have cB2 : V.MM (coeff (ee (V.l ^ 2) V.l) B2) := by
    have h1 := rB2 (ee (V.l ^ 2) V.l)
    have h2 := hFr C V (Fin 2) Bb iBb (ee V.l 1)
    rw [hμ0, cBb, zero_pow hl0.ne', sub_zero] at h2
    have := mm_add h1 h2
    rwa [map_sub, sub_add_cancel] at this
  have kB2 : ∀ i j, j < 1 → coeff (ee i j) (B2 - 1) = 0 := by
    intro i j hj
    have e2 : B2 = mvExp (∑ k ∈ Finset.range V.l, bC (rc (ζ ^ k) γ)) := by
      rw [Formalism.UnitaryBoundIntegral.ubint_mvExp_sum _ _ (fun k _ => ccb _ (rc_cc cγ _))]
      exact Finset.prod_congr rfl fun k _ => by rw [brs, mvExp_rs]
    have hK : ∀ i j, j < 1 → coeff (ee i j) (∑ k ∈ Finset.range V.l, bC (rc (ζ ^ k) γ)) = 0 := by
      intro i j hj
      obtain rfl : j = 0 := by omega
      rw [map_sum]
      exact Finset.sum_eq_zero fun k _ => (bK _ (rc_cc cγ _)).1 i
    rw [map_sub, e2, hEx C _ 1 le_rfl hK i j (by omega), hK i j hj, add_zero, sub_self]

  have lowZ := pw_low cε hl0
  have cA2 : coeff (ee (V.l ^ 2) V.l) A2 =
      PowerSeries.coeff (V.l ^ 2) (phi X V.l ζ γ δ fun i => PowerSeries.coeff 1 (ε i)) := by
    rw [hA2, hEx C _ V.l hl0 (aK _ V.l hl0 lowZ).1 (V.l ^ 2) V.l (by omega), one0 _ _ hl0.ne', zero_add,
      (aK _ V.l hl0 lowZ).2]
    congr 2
    funext i
    exact pw_lead ε hl0 i
  have kA2 : ∀ i j, j < V.l → coeff (ee i j) (A2 - 1) = 0 := by
    intro i j hj
    rw [map_sub, hA2, hEx C _ V.l hl0 (aK _ V.l hl0 lowZ).1 i j (by omega), (aK _ V.l hl0 lowZ).1 i j hj, add_zero,
      sub_self]

  have jA1 : ∀ i j, i ≤ V.l ^ 2 → V.MM (coeff (ee i j) (A1 - 1)) :=
    hGe C V d I κ X hb hBi ζ hζ1 V.l hl0 z ε δ hz hε hδ hrel' hmm (V.l ^ 2) hll
  have hL : coeff (ee (V.l ^ 2) V.l) (A1 * B1) =
      coeff (ee (V.l ^ 2) V.l) B1 + coeff (ee (V.l ^ 2) V.l) ((A1 - 1) * B1) := by
    rw [← map_add]
    congr 1
    ring
  have hR : coeff (ee (V.l ^ 2) V.l) (A2 * B2) = coeff (ee (V.l ^ 2) V.l) A2 + coeff (ee (V.l ^ 2) V.l) B2 := by
    have e : A2 * B2 = A2 + B2 - 1 + (A2 - 1) * (B2 - 1) := by ring
    rw [e, map_add, map_sub, map_add, one0 _ _ hl0.ne', kmul kA2 kB2 _ _ (by omega), sub_zero, add_zero]
  have hJ := jmul jA1 iB1 (V.l ^ 2) V.l le_rfl
  rw [hE', hR, cA2] at hL
  have fin : PowerSeries.coeff V.l (phi X V.l ζ γ δ fun i => PowerSeries.coeff 1 (z i)) ^ V.l -
      PowerSeries.coeff (V.l ^ 2) (phi X V.l ζ γ δ fun i => PowerSeries.coeff 1 (ε i)) =
      -(coeff (ee (V.l ^ 2) V.l) B1 -
        PowerSeries.coeff V.l (phi X V.l ζ γ δ fun i => PowerSeries.coeff 1 (z i)) ^ V.l) +
      (coeff (ee (V.l ^ 2) V.l) B2 - coeff (ee (V.l ^ 2) V.l) ((A1 - 1) * B1)) := by
    linear_combination (-1 : C) * hL
  rw [fin]
  exact mm_add (mm_neg lowerFactorEntryConstant) (mm_sub cB2 hJ)
end Formalism.L2.FormalSeriesBounds
