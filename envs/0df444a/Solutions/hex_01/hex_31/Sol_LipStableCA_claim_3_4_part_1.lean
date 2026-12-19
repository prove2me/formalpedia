-- Prove2me | solution 1 for LipStableCA.claim_3_4_part_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:09.422371+00:00
-- url     : https://prove2.me/submissions/c1a583f9-79aa-412d-be9e-c36c162e3070

import Definitions.hex_75.hex_28.Def_LipStableCA_weightedVCG
open MeasureTheory

open LipStableCA

open MeasureTheory

private theorem weight_nn (z : ℝ) : 0 ≤ weightDensity z := by
  unfold weightDensity; split <;> positivity

private theorem density_cap (z : ℝ) : weightDensity z ≤ 15 / 16 := by
  unfold weightDensity
  split
  · next hz =>
      have h : z^2 ≤ 1 := by nlinarith [hz.1,hz.2]
      nlinarith [sq_nonneg z, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h)]
  · norm_num

private theorem weight_prob : IsProbabilityMeasure weightLaw := by
  let f := fun z : ℝ => (15 : ℝ)/16 * (1 - z^2)^2
  have hf : Continuous f := by unfold f; fun_prop
  have hp : (∫ z in (-1 : ℝ)..1, f z) = 1 := by
    have he : f = fun z : ℝ => (15 : ℝ)/16 * (1 - 2 * z^2 + z^4) := by funext z; unfold f; ring
    rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_add,
      intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,integral_pow,integral_pow,
      intervalIntegral.integral_const]
    · norm_num
    all_goals apply Continuous.intervalIntegrable; fun_prop
  have hd : (fun z => ENNReal.ofReal (weightDensity z)) =
      (Set.Icc (-1:ℝ) 1).indicator (fun z => ENNReal.ofReal (f z)) := by
    funext z; simp [weightDensity,f,Set.indicator]; split <;> simp
  constructor
  rw [weightLaw,hd,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
      (Filter.Eventually.of_forall (fun z => by change 0 ≤ f z; unfold f; positivity)),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),hp,ENNReal.ofReal_one]

local instance wprob : IsProbabilityMeasure weightLaw := weight_prob

local instance wmeasure_prob (n : ℕ) : IsProbabilityMeasure (weightMeasure n) := by
  unfold weightMeasure; infer_instance

private theorem weight_interval {a b : ℝ} (h : a ≤ b) :
    weightLaw.real (Set.Icc a b) ≤ 15/16 * (b-a) := by
  have hle : weightLaw (Set.Icc a b) ≤ ENNReal.ofReal (15/16) * ENNReal.ofReal (b-a) := by
    rw [weightLaw,withDensity_apply _ measurableSet_Icc, ← Real.volume_Icc]
    apply le_trans (lintegral_mono (g := fun _ : ℝ => ENNReal.ofReal (15/16))
      (fun z => ENNReal.ofReal_le_ofReal (density_cap z)))
    simp
  have hh := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (15/16) * ENNReal.ofReal (b-a) ≠ ⊤) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 15/16),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at hh

private theorem weight_reflect (d : ℝ) :
    weightLaw.map (fun x => d - x) = volume.withDensity (fun x => ENNReal.ofReal (weightDensity (d-x))) := by
  have hr := (volume : Measure ℝ).measurePreserving_sub_left d
  have hm : Measurable weightDensity := by
    unfold weightDensity
    exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const
  have hf : Measurable (fun x => ENNReal.ofReal (weightDensity (d-x))) :=
    (hm.comp hr.measurable).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hr.measurable hs,weightLaw, withDensity_apply _ (hr.measurable hs),
    withDensity_apply _ hs]
  have h := setLIntegral_map (μ := (volume : Measure ℝ)) hs hf hr.measurable
  rw [hr.map_eq] at h
  simpa only [sub_sub_cancel] using h.symm

private theorem weight_even : weightLaw.map (fun x => -x) = weightLaw := by
  have h : ∀ x, weightDensity (-x) = weightDensity x := by
    intro x
    have he : -x ∈ Set.Icc (-1 : ℝ) 1 ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
      simp only [Set.mem_Icc]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp [weightDensity,he]
  simpa only [zero_sub,h,weightLaw] using weight_reflect 0

private theorem reflected_le {d x : ℝ} (hd : 0 ≤ d) (hx : x < d/2) :
    weightDensity (d-x) ≤ weightDensity x := by
  by_cases h : d-x ∈ Set.Icc (-1:ℝ) 1
  · have ht : x ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.2]⟩
    have h₁ : (d-x)^2 ≤ 1 := by nlinarith [h.1,h.2]
    have h₂ : x^2 ≤ (d-x)^2 := by nlinarith
    rw [weightDensity,if_pos h,weightDensity,if_pos ht]
    gcongr <;> linarith
  · rw [weightDensity,if_neg h]
    exact weight_nn _

private theorem overlap_measure (d : ℝ) (hd : 0 ≤ d) :
    ∃ C : Measure ℝ, C ≤ weightLaw ∧ C.map (fun x => d-x) = C ∧
      (weightLaw - C) Set.univ = weightLaw (Set.Icc (-(d/2)) (d/2)) := by
  let R := fun x : ℝ => d-x
  have hr : Measurable R := by unfold R; fun_prop
  let A := Set.Ioi (d/2)
  let B := Set.Iio (d/2)
  let M := weightLaw.restrict A
  let C := M + M.map R
  have hm : M.map R = (weightLaw.map R).restrict B := by
    have he : R ⁻¹' B = A := by
      ext x
      change d - x < d/2 ↔ d/2 < x
      constructor <;> intro h <;> linarith
    rw [Measure.restrict_map hr measurableSet_Iio,he]
  have hle : M.map R ≤ weightLaw.restrict Aᶜ := by
    have hsub : B ⊆ Aᶜ := by
      intro x hx
      change x < d/2 at hx
      change ¬d/2 < x
      exact not_lt.mpr hx.le
    apply le_trans _ (Measure.restrict_mono hsub le_rfl)
    rw [hm,show weightLaw.map R = _ from weight_reflect d]
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs,weightLaw,
      withDensity_apply _ (hs.inter measurableSet_Iio),withDensity_apply _ (hs.inter measurableSet_Iio)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (hs.inter (show MeasurableSet B from measurableSet_Iio))] with x hx
    exact ENNReal.ofReal_le_ofReal (reflected_le hd hx.2)
  have hc : C ≤ weightLaw := by
    apply le_trans (add_le_add le_rfl hle)
    exact le_of_eq (Measure.restrict_add_restrict_compl measurableSet_Ioi)
  haveI : IsFiniteMeasure C := isFiniteMeasure_of_le weightLaw hc
  refine ⟨C,hc,?_,?_⟩
  · change C.map R = C
    unfold C
    rw [Measure.map_add _ _ hr,Measure.map_map hr hr,
      show R ∘ R = id by funext x; simp [R],Measure.map_id,add_comm]
  · let L := Set.Iio (-(d/2))
    have ha : weightLaw L = weightLaw A := by
      have he : (fun x : ℝ => -x) ⁻¹' A = L := by
        ext x; change d/2 < -x ↔ x < -(d/2); constructor <;> intro h <;> linarith
      have h := Measure.map_apply (μ := weightLaw) (show Measurable (fun x : ℝ => -x) by fun_prop)
        (show MeasurableSet A from measurableSet_Ioi)
      rw [weight_even,he] at h
      exact h.symm
    have hdis : Disjoint A L := Set.disjoint_left.mpr fun x hx hx' => by
      change d/2 < x at hx
      change x < -(d/2) at hx'
      linarith
    have hmass : C Set.univ = weightLaw (A ∪ L) := by
      rw [measure_union hdis (show MeasurableSet L from measurableSet_Iio),ha]
      simp only [C,M,Measure.add_apply, Measure.map_apply hr MeasurableSet.univ,
        Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    rw [Measure.sub_apply MeasurableSet.univ hc,hmass,← measure_compl
      (show MeasurableSet (A ∪ L) from measurableSet_Ioi.union measurableSet_Iio) (measure_ne_top _ _)]
    congr 1
    ext x
    simp [A,L,Set.mem_Icc,and_comm]

private theorem shift_coupling (d : ℝ) (hd : 0 ≤ d) :
    ∃ P : Measure (ℝ × ℝ), IsProbabilityMeasure P ∧ P.map Prod.fst = weightLaw ∧
      P.map Prod.snd = weightLaw.map (fun x => d - x) ∧
      P.real {p | p.1 ≠ p.2} ≤ 15/16 * d := by
  obtain ⟨C,hc,hs,hres⟩ := overlap_measure d hd
  let R := fun x : ℝ => d-x
  let D := fun x : ℝ => (x,x)
  let E := fun x : ℝ => (x,R x)
  let N := weightLaw-C
  let P := N.map E + C.map D
  have hr : Measurable R := by unfold R; fun_prop
  have hD : Measurable D := measurable_id.prodMk measurable_id
  have hE : Measurable E := measurable_id.prodMk hr
  haveI : IsFiniteMeasure C := isFiniteMeasure_of_le weightLaw hc
  have hN : N + C = weightLaw := Measure.sub_add_cancel_of_le hc
  have hp : P.map Prod.fst = weightLaw := by
    unfold P
    rw [Measure.map_add _ _ measurable_fst,Measure.map_map measurable_fst hE,
      Measure.map_map measurable_fst hD]
    change N.map id + C.map id = weightLaw
    rw [Measure.map_id, Measure.map_id,hN]
  have hq : P.map Prod.snd = weightLaw.map R := by
    unfold P
    rw [Measure.map_add _ _ measurable_snd,Measure.map_map measurable_snd hE,
      Measure.map_map measurable_snd hD]
    change N.map R + C.map id = _
    rw [Measure.map_id,←hN,Measure.map_add _ _ hr,show C.map R = C from hs]
  have hprob : IsProbabilityMeasure P := by
    constructor
    have h := congrArg (fun μ : Measure ℝ => μ Set.univ) hp
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h
  refine ⟨P,hprob,hp,hq,?_⟩
  let S := {p : ℝ × ℝ | p.1 ≠ p.2}
  have hS : MeasurableSet S := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hm : P S ≤ weightLaw (Set.Icc (-(d/2)) (d/2)) := by
    unfold P
    rw [Measure.add_apply, Measure.map_apply hE hS, Measure.map_apply hD hS,
      show D ⁻¹' S = ∅ by ext; simp [D,S],measure_empty,add_zero,← hres]
    exact measure_mono (Set.subset_univ _)
  apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) hm)
  have hw := weight_interval (show -(d/2) ≤ d/2 by linarith)
  rw [show d/2 - -(d/2) = d by ring] at hw
  exact hw

private theorem ordered_coupling (τ : ℝ) (hτ : 0 < τ) (a b : ℝ) (hab : a ≤ b) :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (Y Y' : ℝ × ℝ → ℝ),
      Measurable Y ∧ Measurable Y' ∧
      P.map Y = weightLaw.map (fun z => a + τ * z) ∧ P.map Y' = weightLaw.map (fun z => b + τ * z) ∧
      P.real {ω | Y ω ≠ Y' ω} ≤ 15 / (16 * τ) * |a - b| := by
  let d := (b-a)/τ
  obtain ⟨P,hP,hf,hg,he⟩ := shift_coupling d (div_nonneg (sub_nonneg.mpr hab) hτ.le)
  let f := fun x : ℝ => a + τ*x
  let g := fun x : ℝ => b + τ*x
  have hm : Measurable f := by unfold f; fun_prop
  have hn : Measurable g := by unfold g; fun_prop
  refine ⟨P,hP,f ∘ Prod.fst,f ∘ Prod.snd,hm.comp measurable_fst,hm.comp measurable_snd,?_,?_,?_⟩
  · rw [← Measure.map_map hm measurable_fst,hf]
  · have hfg : f ∘ (fun x => d-x) = g ∘ (fun x => -x) := by
      funext x
      simp only [f,g,d,Function.comp_apply]
      field_simp; ring
    rw [← Measure.map_map hm measurable_snd,hg,Measure.map_map hm (by fun_prop),hfg,
      ← Measure.map_map hn (by fun_prop),weight_even]
  · apply le_trans (measureReal_mono (show {ω : ℝ × ℝ | (f ∘ Prod.fst) ω ≠ (f ∘ Prod.snd) ω} ⊆
        {ω | ω.1 ≠ ω.2} from fun ω h h' => h (congrArg f h')))
    apply he.trans
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    unfold d
    exact le_of_eq (by ring)

theorem solution (τ : ℝ) (hτ : 0 < τ) (a b : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Y Y' : Ω → ℝ),
      Measurable Y ∧ Measurable Y' ∧
      P.map Y = weightLaw.map (fun z => a + τ * z) ∧ P.map Y' = weightLaw.map (fun z => b + τ * z) ∧
      P.real {ω | Y ω ≠ Y' ω} ≤ 15 / (16 * τ) * |a - b| := by
  rcases le_total a b with h|h
  · obtain ⟨P,hP,Y,Y',hy,hy',ha,hb,hc⟩ := ordered_coupling τ hτ a b h
    exact ⟨ℝ × ℝ,inferInstance,P,hP,Y,Y',hy,hy',ha,hb,hc⟩
  · obtain ⟨P,hP,Y,Y',hy,hy',hb,ha,hc⟩ := ordered_coupling τ hτ b a h
    refine ⟨ℝ × ℝ,inferInstance,P,hP,Y',Y,hy',hy,ha,hb,?_⟩
    rw [abs_sub_comm]
    exact (measureReal_mono (show {ω | Y' ω ≠ Y ω} ⊆ {ω | Y ω ≠ Y' ω} from fun _ h => Ne.symm h)).trans hc
