-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bandKernelSplitIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:07:10.247665+00:00
-- url     : https://prove2.me/submissions/f598593f-b17b-4aa3-b300-9268b465c63d

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q δ b a : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hba : b ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (B : Set ℝ) (hB : MeasurableSet B) :
    let D := B ∩ Icc 0 b
    let E := B ∩ Ioc b a
    let M := B ∩ Icc 0 a
    ∀ x ∈ Icc 0 a,
      IntegrableOn (kernel W V δ b x) M ∧
      IntegrableOn (fun y => w W V δ b x y) D ∧
      (∫ y in M,kernel W V δ b x y) =
        (∫ y in D,w W V δ b x y) + (∫ y in E,V (x-y)) ∧
      (x ≤ b → (∫ y in M,kernel W V δ b x y) = ∫ y in D,W (x-y)) := by
  intro D E M x hx
  obtain ⟨hKm,hWm,hShape,hReverse⟩ := Bridges.refractedKernelBandShape X hX q δ b x a
    hq hδ hb hx.1 hx.2 W V hW hV
  have hM : MeasurableSet M := hB.inter measurableSet_Icc
  have hD : MeasurableSet D := hB.inter measurableSet_Icc
  have hE : MeasurableSet E := hB.inter measurableSet_Ioc
  have hDM : D ⊆ M := inter_subset_inter_right B (Icc_subset_Icc_right hba)
  have hEM : E ⊆ M := fun y hy => ⟨hy.1,hb.trans hy.2.1.le,hy.2.2⟩
  haveI : IsFiniteMeasure (volume.restrict M) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top⟩
  have hKI : IntegrableOn (kernel W V δ b x) M := by
    refine (integrable_const (W a+(1+δ*W a)*V a)).mono' hKm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hM (μ := volume)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (hShape y hy.2).1]
    exact (hShape y hy.2).2
  have hEqD : kernel W V δ b x =ᵐ[volume.restrict D] (fun y => w W V δ b x y) := by
    have hNe : ∀ᵐ y ∂(volume.restrict D), y ≠ b := by
      apply ae_iff.mpr
      have hh : {y : ℝ | ¬y ≠ b} = {b} := by ext y; simp
      rw [hh,Measure.restrict_apply (measurableSet_singleton b)]
      exact measure_mono_null inter_subset_left (measure_singleton b)
    filter_upwards [hNe,ae_restrict_mem hD (μ := volume)] with y hne hy
    rw [kernel,if_neg ((lt_of_le_of_ne hy.2.2 hne).not_ge)]
  have hEeq : kernel W V δ b x =ᵐ[volume.restrict E] (fun y => V (x-y)) := by
    filter_upwards [ae_restrict_mem hE (μ := volume)] with y hy
    rw [kernel,if_pos hy.2.1.le]
  have hWI : IntegrableOn (fun y => w W V δ b x y) D := (hKI.mono_set hDM).congr hEqD
  have hUnion : D ∪ E = M := by
    ext y
    constructor
    · rintro (hyp | hyp); exact hDM hyp; exact hEM hyp
    · intro hy
      by_cases h : y ≤ b
      · exact Or.inl ⟨hy.1,hy.2.1,h⟩
      · exact Or.inr ⟨hy.1,lt_of_not_ge h,hy.2.2⟩
  have hdis : Disjoint D E := disjoint_left.mpr fun _ h₁ h₂ => h₂.2.1.not_ge h₁.2.2
  have hInt : (∫ y in M,kernel W V δ b x y) =
      (∫ y in D,w W V δ b x y) + (∫ y in E,V (x-y)) := by
    rw [← hUnion,setIntegral_union hdis hE (hKI.mono_set hDM) (hKI.mono_set hEM),
      integral_congr_ae hEqD,integral_congr_ae hEeq]
  refine ⟨hKI,hWI,hInt,?_⟩
  intro hxb
  have hZ : (∫ y in E,V (x-y)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hE (μ := volume)] with y hy
    exact hV.1 _ (sub_neg.mpr (hxb.trans_lt hy.2.1))
  rw [hInt,hZ,add_zero]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD (μ := volume)] with y hy
  exact hReverse y hy.2 hxb
