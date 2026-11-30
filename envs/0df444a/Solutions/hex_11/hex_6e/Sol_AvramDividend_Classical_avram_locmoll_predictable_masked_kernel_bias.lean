-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_predictable_masked_kernel_bias
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:50:42.00235+00:00
-- url     : https://prove2.me/submissions/bd3153b5-0706-4e9c-af9d-c7b39719848a

import Mathlib
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Use the independent product law and Fubini to transfer a uniform kernel bound. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t)
    (Y : Ω → ℝ) (hY : Measurable[𝓕.rightCont s] Y)
    (W : Set Ω) (hW : MeasurableSet[𝓕.rightCont s] W)
    (F : ℝ → ℝ → ℝ) (hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2))
    (M K : ℝ) (hM : ∀ y z, |F y z| ≤ M) (hK : 0 ≤ K)
    (hb : ∀ ω ∈ W, |∫ ω', F (Y ω) (X.X (t-s) ω') ∂P| ≤ K) :
    |∫ ω, W.indicator (fun ω' => F (Y ω') (X.X t ω' - X.X s ω')) ω ∂P| ≤ K := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let H : Ω → ℝ × ℝ := fun ω => (Y ω, W.indicator (fun _ => (1 : ℝ)) ω)
  let V : Ω → ℝ := fun ω => X.X t ω - X.X s ω
  let Z : Ω → ℝ := X.X (t-s)
  let G : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    if p.1.2 = 1 then F p.1.1 p.2 else 0
  have hHp : Measurable[𝓕.rightCont s] H :=
    hY.prodMk (measurable_const.indicator hW)
  have hHm : Measurable H := hHp.mono (𝓕.rightCont.le s) le_rfl
  have hXm (u : ℝ≥0) : Measurable (X.X u) := (X.adapted u).mono (𝓕.le u) le_rfl
  have hVm : Measurable V := (hXm t).sub (hXm s)
  have hZm : Measurable Z := hXm _
  have hi : IndepFun H V P := by
    exact indep_of_indep_of_le_left (levy_indepIncrements_rightCont X s t hst).symm hHp.comap_le
  have hmap : P.map (fun ω => (H ω, V ω)) = (P.map H).prod (P.map Z) := by
    rw [hi.map_prod_eq_prod_map_map hHm.aemeasurable hVm.aemeasurable]
    rw [(X.stationaryIncrements s t hst).map_eq]
  have hG : Measurable G := by
    apply Measurable.ite
    · exact measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
    · exact hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_const
  letI : IsProbabilityMeasure (P.map H) := Measure.isProbabilityMeasure_map hHm.aemeasurable
  letI : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZm.aemeasurable
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hGi : Integrable G ((P.map H).prod (P.map Z)) := by
    refine (integrable_const (μ := (P.map H).prod (P.map Z)) M).mono'
      hG.aestronglyMeasurable (Eventually.of_forall ?_)
    intro p
    change |G p| ≤ M
    by_cases h : p.1.2 = 1
    · simpa only [G, if_pos h] using hM p.1.1 p.2
    · simpa only [G, if_neg h, abs_zero] using hM0
  have hinner : StronglyMeasurable (fun p : ℝ × ℝ => ∫ z, G (p,z) ∂(P.map Z)) :=
    hG.stronglyMeasurable.integral_prod_right'
  have heq : (∫ ω, G (H ω,V ω) ∂P) =
      ∫ ω, ∫ ω', G (H ω,Z ω') ∂P ∂P := by
    rw [← integral_map_of_stronglyMeasurable (hHm.prodMk hVm) hG.stronglyMeasurable,
      hmap, integral_prod G hGi,
      integral_map_of_stronglyMeasurable hHm hinner]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    exact integral_map_of_stronglyMeasurable hZm
      (hG.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  have hmask (ω : Ω) (z : ℝ) :
      G (H ω,z) = W.indicator (fun _ => F (Y ω) z) ω := by
    by_cases h : ω ∈ W
    · simp [G,H,Set.indicator_of_mem h]
    · simp [G,H,Set.indicator_of_notMem h]
  have hout : (∫ ω, W.indicator (fun ω' => F (Y ω') (V ω')) ω ∂P) =
      ∫ ω, ∫ ω', G (H ω,Z ω') ∂P ∂P := by
    rw [← heq]
    apply integral_congr_ae
    exact Eventually.of_forall (fun ω => (hmask ω (V ω)).symm)
  rw [show (fun ω => W.indicator (fun ω' => F (Y ω') (X.X t ω' - X.X s ω')) ω) =
      (fun ω => W.indicator (fun ω' => F (Y ω') (V ω')) ω) from rfl, hout]
  have hh : ∀ ω, |∫ ω', G (H ω,Z ω') ∂P| ≤ K := by
    intro ω
    by_cases h : ω ∈ W
    · simpa [G,H,Set.indicator_of_mem h,Z] using hb ω h
    · simp [G,H,Set.indicator_of_notMem h,hK]
  simpa [Real.norm_eq_abs, Measure.real] using
    (norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => ∫ ω', G (H ω,Z ω') ∂P) (C := K)
      (Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hh ω)))
