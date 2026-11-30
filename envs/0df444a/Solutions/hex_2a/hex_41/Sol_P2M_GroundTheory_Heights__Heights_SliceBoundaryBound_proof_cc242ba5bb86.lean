-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_proof_cc242ba5bb86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:47:44.374991+00:00
-- url     : https://prove2.me/submissions/a842f115-9e37-495a-9b54-de94c26f8720

import Mathlib
import Definitions.hex_f6.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBoundaryBound
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_d8.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSymm
import Definitions.hex_9d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeChartGram
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_06.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBoundaryBound
import Theorems.hex_14.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_exists_psh_nhd_67e492705b25
import Theorems.hex_2d.hex_29.Thm_P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_abs_le_of_sq_le_26fe227cf318
import Theorems.hex_18.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_vecCons_log_eq_341d46e439f3
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5c.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ChartDehomog_proof_43d0929de030
import Theorems.hex_b6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChartLocDomain_proof_34872f657b6a
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_4f.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_ConeChartArea_proof_7d0f995af667
import Theorems.hex_d6.hex_18.Thm_P2M_GroundTheory_Heights__Heights_ConeChartGram_proof_cd27f05542a1
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_78.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralMass_proof_0af09eb068df
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_22.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_abs_sheetSum_sub_le_cf344494087b
import Theorems.hex_a6.hex_38.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_analyticAt_of_isSheetAt_53bfd87cf7f8
import Theorems.hex_7b.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_final_bound_c07343cad33a
import Theorems.hex_96.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_integrable_chartDens_a8487f280a6d
import Theorems.hex_82.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_measurable_chartDens_139c3ef937de
import Theorems.hex_0d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_proof_36490bd2ce50
import Theorems.hex_74.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_term_bound_3573df0163f5
import Theorems.hex_64.hex_64.Thm_P2M_GroundTheory_Heights__Heights_CutOffGradient_proof_81aaa98bdfc1
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_fb.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_FormIntPos_proof_e8b316c8120e
import Theorems.hex_c3.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_FormIntSymm_proof_9a40e923f73c
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_e3.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HermNorm_contDiffOn_log_dualNorm_e8475040d0f2
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_b9.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvLevi_proof_7fb2d2bd56ad
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_73.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_MaDensLeibniz_proof_683f795c1327
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_c5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594
import Theorems.hex_8c.hex_18.Thm_P2M_GroundTheory_Heights__Heights_SheetLogNormDens_proof_dc9f6fff1bc6
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_0a.hex_22.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_proof_e1b010564976
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6
import Theorems.hex_28.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_abs_chartDens_le_2f3f1c71cee6
import Theorems.hex_3a.hex_60.Thm_P2M_GroundTheory_Heights__Heights_bounded_of_degree_zero_dbafb3416947
import Theorems.hex_bb.hex_94.Thm_P2M_GroundTheory_Heights__Heights_chartAbsDens_nonneg_5c6d71b76cc7
import Theorems.hex_63.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_contDiffOn_log_dualNorm_a92d55d266bf
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ne_zero_of_mem_zeroSet_slice_195945c55013
import Theorems.hex_c3.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_vecCons_comp_613af14c7f72
import Theorems.hex_ad.hex_7d.Thm_ReciprocityTheory_AnForm_A_gradDensCauchySchwarz_thm
import Theorems.hex_ee.hex_40.Thm_ReciprocityTheory_AnForm_A_gradDensNonneg_thm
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi CutOffBoundaryBound
open scoped ContDiff
noncomputable section
open SliceBoundaryBound
namespace GroundTheory.Heights₂.Heights
namespace SliceBoundaryBound
theorem _root_.solution (hM : ChartMassCompact.Statement) (hSM : SliceFormMass.Statement) :
    SliceBoundaryBound.Statement := by
  intro n e h W g ℓ A F G hW hg hℓ hA hF0 hG0 hFs hGs
  obtain ⟨hIp, hdim, -⟩ := SliceIdeal.proof n (e + 1) W g ℓ hW hg hℓ
  have hZ0 : ∀ x ∈ zeroSet (W ⊔ Ideal.span {linForm ℓ - 1}), x ≠ 0 :=
    fun x hx => ne_zero_of_mem_zeroSet_slice hx
  have hU0 : IsOpen {x : Fin n → ℂ | x ≠ 0} := isOpen_ne
  have hsm : ∀ f : (Fin n → ℂ) → ℝ, ContDiffOn ℝ ∞ f {x | x ≠ 0} →
      SmoothNear (zeroSet (W ⊔ Ideal.span {linForm ℓ - 1})) f :=
    fun f hf => ⟨_, hU0, fun x hx => hZ0 x hx, hf⟩
  have hLs : ContDiffOn ℝ ∞ (fun x : Fin n → ℂ => Real.log (h.dualNorm x)) {x | x ≠ 0} :=
    (contDiffOn_log_dualNorm h).mono fun x hx => hx
  have hω : ∀ i : Fin e, SmoothNear (zeroSet (W ⊔ Ideal.span {linForm ℓ - 1}))
      ((fun _ x => Real.log (h.dualNorm x)) i : (Fin n → ℂ) → ℝ) := fun _ => hsm _ hLs
  have hcons : ∀ (f : (Fin n → ℂ) → ℝ) (ψ : Fin e → (Fin n → ℂ) → ℝ),
      SmoothNear (zeroSet (W ⊔ Ideal.span {linForm ℓ - 1})) f →
      (∀ i, SmoothNear (zeroSet (W ⊔ Ideal.span {linForm ℓ - 1})) (ψ i)) →
      ∀ i, SmoothNear (zeroSet (W ⊔ Ideal.span {linForm ℓ - 1})) (vecCons f ψ i) := by
    intro f ψ hf hψ i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hf
    · simpa using hψ i
  have hoff : ∀ f : (Fin n → ℂ) → ℝ, ContinuousOn f {x | x ≠ 0} →
      ContinuousOn f (zeroSet (W ⊔ Ideal.span {linForm ℓ - 1})) :=
    fun f hf => hf.mono fun x hx => hZ0 x hx
  have hFc : ContinuousOn F {x | x ≠ 0} := hFs.continuousOn
  have hGc : ContinuousOn G {x | x ≠ 0} := hGs.continuousOn

  have hslice : ∀ w f : (Fin n → ℂ) → ℝ, (∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → w (t • x) = w x) →
      ContinuousOn w {x | x ≠ 0} → (∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → f (t • x) = f x) →
      ContDiffOn ℝ ∞ f {x | x ≠ 0} →
      Integrable (chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A w
        (vecCons f fun _ x => Real.log (h.dualNorm x))) := by
    intro w f hw0 hwc hf0 hfs
    have hI := hSM n e h W g ℓ A w (vecCons 0 fun _ => 1) (vecCons f fun _ _ => 0) hW hg hℓ hA hw0 hwc
      (fun k => Fin.cases (fun t x ht => by simpa using hf0 t x ht) (fun i t x _ => by simp) k)
      (fun k => Fin.cases (by simpa using hfs) (fun i => by simpa using contDiffOn_const) k)
    rw [← vecCons_log_eq] at hI
    exact hI.mono' (measurable_chartDens hIp hdim hA (hoff w hwc) (hcons _ _ (hsm f hfs) hω)).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using abs_chartDens_le _ A _ _ y)
  have hG2 : ∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → (fun x => G x ^ 2) (t • x) = (fun x => G x ^ 2) x :=
    fun t x ht => by simp only [hG0 t x ht]
  have hf₁ := hslice (fun x => G x ^ 2) (fun x => F x ^ 2 / 2) hG2 (hGc.pow 2)
    (fun t x ht => by simp only [hF0 t x ht]) ((hFs.pow 2).div_const 2)
  have hf₂ := hslice (fun x => G x ^ 2 * F x) F (fun t x ht => by simp only [hG0 t x ht, hF0 t x ht])
    ((hGc.pow 2).mul hFc) hF0 hFs
  set Φ := ∫ y, (chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => G x ^ 2)
      (vecCons (fun x => F x ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
    chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => G x ^ 2 * F x)
      (vecCons F fun _ x => Real.log (h.dualNorm x)) y) with hΦ

  obtain ⟨M₀, hM₀⟩ := bounded_of_degree_zero (fun x => G x * F x)
    (fun t x ht => by simp only [hG0 t x ht, hF0 t x ht]) (hGc.mul hFc)
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  refine ⟨max M₀ (2 * 1 * √(max Φ 1)), le_max_of_le_left hM₀0, fun χ hχ hχcs => ?_⟩
  have hχc : Continuous χ := hχ.continuous
  have hχn := hsm χ hχ.contDiffOn
  have hχFn := hsm (fun x => χ x * F x) (hχ.contDiffOn.mul hFs)
  have hχ2n := hsm (fun x => χ x ^ 2 / 2) ((hχ.pow 2).div_const 2).contDiffOn
  have hFn := hsm F hFs
  have hχ2cs : HasCompactSupport (fun x => χ x ^ 2 / 2) := hχcs.mono fun x hx h0 => hx (by simp [h0])
  have hD₁ := integrable_chartDens hM hIp hdim hA (hoff G hGc) (hcons _ _ hχFn hω)
    (Or.inr ⟨0, by rw [Matrix.cons_val_zero]; exact (hχcs.mul_right : HasCompactSupport (χ * F))⟩)
  have hD₂ := integrable_chartDens hM hIp hdim hA (f := fun x => χ x * G x)
    (hχc.continuousOn.mul (hoff G hGc)) (hcons _ _ hFn hω)
    (Or.inl (hχcs.mul_right : HasCompactSupport (χ * G)))
  have ha := hM n (e + 1) _ A (fun _ => 1) _ hIp hdim hA continuousOn_const (hcons _ _ hχn hω)
    (Or.inr ⟨0, by rw [Matrix.cons_val_zero]; exact hχcs⟩)
  have he₁ := integrable_chartDens hM hIp hdim hA (f := fun _ => 1) continuousOn_const (hcons _ _ hχ2n hω)
    (Or.inr ⟨0, by rw [Matrix.cons_val_zero]; exact hχ2cs⟩)
  have he₂ := integrable_chartDens hM hIp hdim hA (f := χ) hχc.continuousOn (hcons _ _ hχn hω)
    (Or.inl hχcs)
  have hle2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

  have key : ∀ t > 0, ∀ y,
      |chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A G
          (vecCons (fun x => χ x * F x) fun _ x => Real.log (h.dualNorm x)) y -
        chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => χ x * G x)
          (vecCons F fun _ x => Real.log (h.dualNorm x)) y| ≤
      M₀ * chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
          (vecCons χ fun _ x => Real.log (h.dualNorm x)) y +
      1 * t * (chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
          (vecCons (fun x => χ x ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
        chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A χ (vecCons χ fun _ x => Real.log (h.dualNorm x)) y) +
      1 / t * (chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => G x ^ 2)
          (vecCons (fun x => F x ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
        chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => G x ^ 2 * F x)
          (vecCons F fun _ x => Real.log (h.dualNorm x)) y) := by
    intro t ht y
    have hfin := (FibreBound.proof n (e + 1) _ A hIp hdim hA y).2.1
    unfold chartDens chartAbsDens
    refine abs_sheetSum_sub_le hfin _ _ _ _ _ _ _ _ _ _ fun x hx s hs => ?_
    obtain ⟨hxZ, hAx⟩ := hx
    have hsx : s y = x := by
      obtain ⟨_, _, _, _, h, -⟩ := hs
      rw [← hAx]
      exact h
    have han : AnalyticAt ℂ s y := by
      rw [← hAx]
      exact analyticAt_of_isSheetAt hs
    have hsc : ContDiffAt ℝ 2 s y := han.restrictScalars.contDiffAt
    have hy0 : s y ≠ 0 := hsx ▸ hZ0 x hxZ
    have c2 : ∀ f : (Fin n → ℂ) → ℝ, ContDiffOn ℝ ∞ f {x | x ≠ 0} → ContDiffAt ℝ 2 (f ∘ s) y :=
      fun f hf => ((hf.contDiffAt (hU0.mem_nhds hy0)).of_le hle2).comp y hsc
    have hχs := c2 χ hχ.contDiffOn
    have hFs' := c2 F hFs
    obtain ⟨U, hUo, hyU, hC2, hlev⟩ := exists_psh_nhd h han hy0
    simp only [vecCons_comp]
    have e₁ : maDens (Fin.cons ((fun x => χ x * F x) ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y =
        (χ ∘ s) y * maDens (Fin.cons (F ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y +
          (F ∘ s) y * maDens (Fin.cons (χ ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y +
            gradDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (χ ∘ s) (F ∘ s) y +
            gradDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (F ∘ s) (χ ∘ s) y :=
      (MaDensLeibniz.proof e (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (χ ∘ s) (F ∘ s) y hχs hFs').1
    have e₂ : maDens (Fin.cons ((fun x => χ x ^ 2 / 2) ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y =
        (χ ∘ s) y * maDens (Fin.cons (χ ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y +
          gradDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (χ ∘ s) (χ ∘ s) y :=
      (MaDensLeibniz.proof e (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (χ ∘ s) (χ ∘ s) y hχs hχs).2
    have e₃ : maDens (Fin.cons ((fun x => F x ^ 2 / 2) ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y =
        (F ∘ s) y * maDens (Fin.cons (F ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y +
          gradDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (F ∘ s) (F ∘ s) y :=
      (MaDensLeibniz.proof e (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (F ∘ s) (F ∘ s) y hFs' hFs').2
    have hEχ := gradDensNonneg_thm e (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (χ ∘ s) U hUo
      (fun _ => hC2) (fun _ => hlev) y hyU
    have hEF := gradDensNonneg_thm e (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (F ∘ s) U hUo
      (fun _ => hC2) (fun _ => hlev) y hyU
    have h₁ := abs_le_of_sq_le hEχ (gradDensCauchySchwarz_thm e
      (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (χ ∘ s) (F ∘ s) U hUo (fun _ => hC2) (fun _ => hlev) y hyU)
    have h₂ := abs_le_of_sq_le hEF (gradDensCauchySchwarz_thm e
      (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) (F ∘ s) (χ ∘ s) U hUo (fun _ => hC2) (fun _ => hlev) y hyU)
    rw [e₁, e₂, e₃]
    simp only [Function.comp_apply, hsx] at hEχ hEF h₁ h₂ ⊢
    rw [show ∀ m E : ℝ, 1 * (χ x * m + E) - χ x * m = 1 * E from fun m E => by ring,
      show ∀ m E : ℝ, G x ^ 2 * (F x * m + E) - G x ^ 2 * F x * m = G x ^ 2 * E from fun m E => by ring]
    exact term_bound ht zero_le_one (hM₀ x) hEχ hEF h₁ h₂

  refine final_bound zero_le_one (integral_nonneg fun y => chartAbsDens_nonneg _ A _ _ y) fun t ht => ?_
  set D₁ := chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A G
    (vecCons (fun x => χ x * F x) fun _ x => Real.log (h.dualNorm x)) with hD₁def
  set D₂ := chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => χ x * G x)
    (vecCons F fun _ x => Real.log (h.dualNorm x)) with hD₂def
  set a := chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
    (vecCons χ fun _ x => Real.log (h.dualNorm x)) with hadef
  set e₁ := chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
    (vecCons (fun x => χ x ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) with he₁def
  set e₂ := chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A χ
    (vecCons χ fun _ x => Real.log (h.dualNorm x)) with he₂def
  set f₁ := chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => G x ^ 2)
    (vecCons (fun x => F x ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) with hf₁def
  set f₂ := chartDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => G x ^ 2 * F x)
    (vecCons F fun _ x => Real.log (h.dualNorm x)) with hf₂def
  have h1 : chartInt (W ⊔ Ideal.span {linForm ℓ - 1}) A G
        (vecCons (fun x => χ x * F x) fun _ x => Real.log (h.dualNorm x)) -
      chartInt (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => χ x * G x)
        (vecCons F fun _ x => Real.log (h.dualNorm x)) = ∫ y, (D₁ y - D₂ y) :=
    (integral_sub hD₁ hD₂).symm
  have h2 : chartInt (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
        (vecCons (fun x => χ x ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) -
      chartInt (W ⊔ Ideal.span {linForm ℓ - 1}) A χ (vecCons χ fun _ x => Real.log (h.dualNorm x)) =
      ∫ y, (e₁ y - e₂ y) := (integral_sub he₁ he₂).symm
  have h3 : ∫ y, (M₀ * a y + 1 * t * (e₁ y - e₂ y) + 1 / t * (f₁ y - f₂ y)) =
      M₀ * (∫ y, a y) + 1 * t * (∫ y, (e₁ y - e₂ y)) + 1 / t * Φ := by
    rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
    all_goals first
      | exact ha.const_mul _
      | exact (he₁.sub he₂).const_mul _
      | exact (hf₁.sub hf₂).const_mul _
      | exact (ha.const_mul _).add ((he₁.sub he₂).const_mul _)
  rw [h1, h2, ← h3]
  refine le_trans ?_ (integral_mono (hD₁.sub hD₂).abs (((ha.const_mul _).add ((he₁.sub he₂).const_mul _)).add
    ((hf₁.sub hf₂).const_mul _)) fun y => key t ht y)
  exact (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fun y => D₁ y - D₂ y :
    |∫ y, (D₁ y - D₂ y)| ≤ ∫ y, |D₁ y - D₂ y|)
end SliceBoundaryBound
end GroundTheory.Heights₂.Heights
