-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_proof_a59bf8e061e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:47:41.843263+00:00
-- url     : https://prove2.me/submissions/68fd0e49-fd66-4338-85ed-65366c88dffb

import Mathlib
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceTubeBandAbsEnergy
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_8f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandAbsEnergy
import Theorems.hex_85.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_energyDens_mono_d47f979c42f8
import Theorems.hex_21.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_energyDens_sum_9723126d07f8
import Theorems.hex_43.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_neg_log_norm_le_4d48505522dd
import Theorems.hex_85.hex_10.Thm_P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_integrable_band_916210d5bb6d
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5c.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ChartDehomog_proof_43d0929de030
import Theorems.hex_b6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChartLocDomain_proof_34872f657b6a
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_e9.hex_30.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_proof_e9b099c76968
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_fb.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_FormIntPos_proof_e8b316c8120e
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_73.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_MaDensLeibniz_proof_683f795c1327
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_c5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_13.hex_76.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_proof_4d484e8b5e4e
import Theorems.hex_0a.hex_22.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_proof_e1b010564976
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SliceBandAbsEnergy
theorem _root_.solution (hLI : LogIntegrable.Statement) (hNN : LogNormEnergyDensNonneg.Statement)
    (hTube : SliceTubeBandAbsEnergy.Statement) : SliceBandAbsEnergy.Statement := by
  classical
  intro n e h J F u ℓ hJ hF hu hℓ hℓW
  obtain ⟨r₀, C₁, hC₁⟩ := hTube n e h J F u ℓ hJ hF hu hℓ hℓW
  by_cases hA : ∃ A : Matrix (Fin (e + 1)) (Fin n) ℂ, IsFiniteProjection (J ⊔ Ideal.span {linForm ℓ - 1}) A
  swap
  · refine ⟨0, fun a b _ => ?_⟩
    simp only [varInt, dif_neg hA, sub_zero, zero_mul, le_refl]
  obtain ⟨hprime, hdim, -⟩ := SliceIdeal.proof n (e + 1) J F ℓ hJ hF hℓ
  have huS := (SliceIdeal.proof n (e + 1) J F ℓ hJ hF hℓ).2.2 u hu
  have hAp := hA.choose_spec
  have hfin : ∀ y, (fibre (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose y).Finite := fun y =>
    (FibreBound.proof n (e + 1) _ _ hprime hdim hAp y).2.1
  have hint := SliceBandAbsEnergy.integrable_band hLI h hprime hdim hAp huS

  have hE : ∀ a b : ℝ,
      varInt (J ⊔ Ideal.span {linForm ℓ - 1}) (e + 1)
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x)
          (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) -
        varInt (J ⊔ Ideal.span {linForm ℓ - 1}) (e + 1)
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x *
              Real.log (h.dualNorm x))
          (fun _ x => Real.log (h.dualNorm x)) =
      ∫ y, (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x)
          (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
        chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x *
              Real.log (h.dualNorm x))
          (fun _ x => Real.log (h.dualNorm x)) y) := by
    intro a b
    simp only [varInt, dif_pos hA, chartInt]
    rw [integral_sub (hint a b).1 (hint a b).2]

  have hwmono : ∀ a b a' b' : ℝ, (∀ x ∈ zeroSet (J ⊔ Ideal.span {linForm ℓ - 1}),
      a ≤ Real.log (h.dualNorm x) → Real.log (h.dualNorm x) ≤ b →
        a' ≤ Real.log (h.dualNorm x) ∧ Real.log (h.dualNorm x) ≤ b') →
      ∀ x ∈ zeroSet (J ⊔ Ideal.span {linForm ℓ - 1}),
        |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x ≤
          |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a' ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b'}.indicator (fun _ => 1) x := by
    intro a b a' b' hsub x hx
    by_cases hxB : a ≤ Real.log (h.dualNorm x) ∧ Real.log (h.dualNorm x) ≤ b
    · have hxB' := hsub x hx hxB.1 hxB.2
      rw [Set.indicator_of_mem (show x ∈ {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b} from hxB),
        Set.indicator_of_mem (show x ∈ {y | a' ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b'} from hxB')]
    · rw [Set.indicator_of_notMem (show x ∉ {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b} from hxB),
        mul_zero]
      exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

  set L := -Real.log (h.norm ℓ) with hL
  have hunit : ∀ r : ℝ,
      ∫ y, (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | r ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ r + 1}.indicator (fun _ => 1) x)
          (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
        chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | r ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ r + 1}.indicator (fun _ => 1) x *
              Real.log (h.dualNorm x))
          (fun _ x => Real.log (h.dualNorm x)) y) ≤
      max C₁ (∫ y, (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | L ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ r₀ + 1}.indicator (fun _ => 1) x)
          (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
        chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | L ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ r₀ + 1}.indicator (fun _ => 1) x *
              Real.log (h.dualNorm x))
          (fun _ x => Real.log (h.dualNorm x)) y)) := by
    intro r
    rcases le_or_gt r₀ r with hr | hr
    · rw [← hE]
      exact (hC₁ r hr).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine integral_mono ((hint r (r + 1)).1.sub (hint r (r + 1)).2)
        ((hint L (r₀ + 1)).1.sub (hint L (r₀ + 1)).2) fun y => ?_
      refine SliceBandAbsEnergy.energyDens_mono hNN h (hwmono r (r + 1) L (r₀ + 1) ?_) (hfin y)
      intro x hx _ h2
      exact ⟨SliceBandAbsEnergy.neg_log_norm_le hx, by linarith⟩
  set C₂ := max C₁ (∫ y, (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | L ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ r₀ + 1}.indicator (fun _ => 1) x)
          (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
        chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | L ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ r₀ + 1}.indicator (fun _ => 1) x *
              Real.log (h.dualNorm x))
          (fun _ x => Real.log (h.dualNorm x)) y)) with hC₂
  refine ⟨max C₂ 0, fun a b hab => ?_⟩
  rw [hE]
  set N := ⌊b - a⌋₊ with hN

  have hcover : ∀ x,
      |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
          {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x ≤
        ∑ k ∈ Finset.range (N + 1), |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
          {y | a + k ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ a + k + 1}.indicator (fun _ => 1) x := by
    intro x
    have hnn : ∀ k ∈ Finset.range (N + 1), 0 ≤ |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
        {y | a + k ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ a + k + 1}.indicator (fun _ => 1) x :=
      fun k _ => mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    by_cases hxB : a ≤ Real.log (h.dualNorm x) ∧ Real.log (h.dualNorm x) ≤ b
    · set k := ⌊Real.log (h.dualNorm x) - a⌋₊ with hk
      have hk0 : 0 ≤ Real.log (h.dualNorm x) - a := by linarith [hxB.1]
      have hkN : k ≤ N := Nat.floor_le_floor (by linarith [hxB.2])
      have hk1 : (k : ℝ) ≤ Real.log (h.dualNorm x) - a := Nat.floor_le hk0
      have hk2 : Real.log (h.dualNorm x) - a < k + 1 := Nat.lt_floor_add_one _
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)))
      rw [Set.indicator_of_mem (show x ∈ {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b} from hxB),
        Set.indicator_of_mem (show x ∈ {y | a + (k : ℝ) ≤ Real.log (h.dualNorm y) ∧
          Real.log (h.dualNorm y) ≤ a + k + 1} from ⟨by linarith, by linarith⟩)]
    · rw [Set.indicator_of_notMem (show x ∉ {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b} from hxB),
        mul_zero]
      exact Finset.sum_nonneg hnn

  have hpt : ∀ y,
      chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x)
          (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
        chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x *
              Real.log (h.dualNorm x))
          (fun _ x => Real.log (h.dualNorm x)) y ≤
      ∑ k ∈ Finset.range (N + 1),
        (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a + k ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ a + k + 1}.indicator (fun _ => 1) x)
          (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
        chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a + k ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ a + k + 1}.indicator (fun _ => 1) x *
              Real.log (h.dualNorm x))
          (fun _ x => Real.log (h.dualNorm x)) y) := by
    intro y
    have hs := SliceBandAbsEnergy.energyDens_sum h (Finset.range (N + 1))
      (fun (k : ℕ) x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
        {y | a + k ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ a + k + 1}.indicator (fun _ => 1) x)
      (hfin y)
    beta_reduce at hs
    rw [← hs]
    exact SliceBandAbsEnergy.energyDens_mono hNN h (fun x _ => hcover x) (hfin y)
  have hsumint : ∀ k ∈ Finset.range (N + 1), Integrable fun y =>
      chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a + k ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ a + k + 1}.indicator (fun _ => 1) x)
          (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
        chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) hA.choose
          (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
            {y | a + k ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ a + k + 1}.indicator (fun _ => 1) x *
              Real.log (h.dualNorm x))
          (fun _ x => Real.log (h.dualNorm x)) y :=
    fun k _ => (hint (a + k) (a + k + 1)).1.sub (hint (a + k) (a + k + 1)).2
  refine (integral_mono ((hint a b).1.sub (hint a b).2) (integrable_finsetSum _ hsumint) hpt).trans ?_
  rw [integral_finsetSum _ hsumint]
  refine (Finset.sum_le_sum fun (k : ℕ) _ => (hunit (a + (k : ℝ))).trans (le_max_left C₂ 0)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ b - a + 1 := by
    push_cast
    linarith [Nat.floor_le (show 0 ≤ b - a by linarith)]
  exact mul_le_mul_of_nonneg_right hN1 (le_max_right _ _) |>.trans_eq (mul_comm _ _)
end SliceBandAbsEnergy
end GroundTheory.Heights₂.Heights
