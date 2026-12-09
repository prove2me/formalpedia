-- Prove2me | solution 1 for Noba2021.Bridges.discountedReserveOccupationMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:07:39.216681+00:00
-- url     : https://prove2.me/submissions/7a3a1c34-e05a-4add-941c-ee9ed296901a

import Theorems.hex_f8.hex_15.Thm_Noba2021_Bridges_positiveDiscountedOccupation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℝ → Ω → ℝ)
    (a b q : ℝ) (hab : a<b) (hb : 0≤b) (hq : 0<q)
    (hm : Measurable (fun z : Ω×ℝ => Y z.2 z.1))
    (hY : ∀ᵐ ω ∂P, Y 0 ω=b ∧ (∀ t≥0, Y t ω∈Icc 0 b) ∧
      ContinuousWithinAt (fun t => Y t ω) (Ici (0:ℝ)) 0) :
    ∃ κ : Measure ℝ, IsFiniteMeasure κ ∧ κ (Icc 0 b)ᶜ=0 ∧
      0<κ (Icc ((a+b)/2) b) ∧
      ∀ f : ℝ → ℝ, Measurable f → Integrable f κ → (∫ y,f y ∂κ)=
        ∫ ω, ∫ t in Ici (0:ℝ), Real.exp (-q*t)*f (Y t ω) ∂(volume : Measure ℝ) ∂P := by
  let v : Measure ℝ := (volume.restrict (Ici (0:ℝ))).withDensity
    (fun t => ENNReal.ofReal (Real.exp (-q*t)))
  let Z (z : Ω×ℝ) := Y z.2 z.1
  let κ := (P.prod v).map Z
  have hD : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-q*t))) := by fun_prop
  have hv : IsFiniteMeasure v := by
    refine ⟨?_⟩
    unfold v
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun t => (Real.exp_pos (-q*t)).le))).mp
    exact ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0)).hasFiniteIntegral
  have hV : v (Ici (0:ℝ))ᶜ=0 := by
    unfold v
    rw [withDensity_apply _ measurableSet_Ici.compl,Measure.restrict_restrict measurableSet_Ici.compl]
    rw [compl_inter_self,Measure.restrict_empty,lintegral_zero_measure]
  have hκ : IsFiniteMeasure κ := inferInstance
  have hS : κ (Icc 0 b)ᶜ=0 := by
    rw [Measure.map_apply hm measurableSet_Icc.compl,Measure.prod_apply (hm measurableSet_Icc.compl)]
    have hZ : (fun ω => v (Prod.mk ω ⁻¹' (Z ⁻¹' (Icc 0 b)ᶜ)))=ᵐ[P] (fun _ => 0) :=
      hY.mono (fun ω ho => measure_mono_null (fun t ht ht' => ht (ho.2.1 t ht')) hV)
    rw [lintegral_congr_ae hZ,lintegral_zero]
  have hPos := Noba2021.Bridges.positiveDiscountedOccupation P Y ((a+b)/2) b q
    (by linarith) hm (hY.mono fun _ ho => ⟨ho.1,ho.2.2⟩)
  have he (ω : Ω) : v (Prod.mk ω ⁻¹' (Z ⁻¹' Icc ((a+b)/2) b)) =
      ∫⁻ t in Ici (0:ℝ),
        (Icc ((a+b)/2) b).indicator (fun _ => ENNReal.ofReal (Real.exp (-q*t))) (Y t ω) ∂volume := by
    let A : Set ℝ := {t | Y t ω∈Icc ((a+b)/2) b}
    have hA : MeasurableSet A := (hm.comp (measurable_const.prodMk measurable_id)) measurableSet_Icc
    change v A=_
    unfold v
    rw [withDensity_apply _ hA,← lintegral_indicator hA]
    apply lintegral_congr
    intro t
    by_cases h : Y t ω∈Icc ((a+b)/2) b
    · rw [indicator_of_mem (show t∈A from h),indicator_of_mem h]
    · rw [indicator_of_notMem (show t∉A from h),indicator_of_notMem h]
  have hκp : 0<κ (Icc ((a+b)/2) b) := by
    rw [Measure.map_apply hm measurableSet_Icc,Measure.prod_apply (hm measurableSet_Icc)]
    rw [lintegral_congr_ae (Eventually.of_forall he)]
    apply hPos.trans_eq
    apply lintegral_congr_ae
    filter_upwards [hY] with ω ho
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ici (a:=(0:ℝ)))] with t ht
    have H := (ho.2.1 t ht).2
    by_cases h : (a+b)/2≤Y t ω
    · rw [indicator_of_mem (show Y t ω∈Ici ((a+b)/2) from h),indicator_of_mem (show Y t ω∈Icc ((a+b)/2) b from ⟨h,H⟩)]
    · rw [indicator_of_notMem (show Y t ω∉Ici ((a+b)/2) from h),indicator_of_notMem (show Y t ω∉Icc ((a+b)/2) b from fun hh => h hh.1)]
  refine ⟨κ,hκ,hS,hκp,fun f hf hi => ?_⟩
  have hF (ω : Ω) : (∫ t,f (Y t ω) ∂v) =
      ∫ t in Ici (0:ℝ),Real.exp (-q*t)*f (Y t ω) ∂volume := by
    unfold v
    rw [integral_withDensity_eq_integral_toReal_smul hD
      (Eventually.of_forall (fun t => ENNReal.ofReal_lt_top))]
    simp_rw [smul_eq_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change (∫ y,f y ∂(P.prod v).map Z)=_
  have H := (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp hi
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have HH : Integrable (fun p : Ω×ℝ => f (Y p.2 p.1)) (P.prod v) := H
  rw [integral_prod _ HH]
  simp_rw [hF]
