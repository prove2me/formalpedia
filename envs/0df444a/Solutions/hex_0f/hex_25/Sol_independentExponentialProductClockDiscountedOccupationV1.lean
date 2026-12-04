-- Prove2me | solution 1 for independentExponentialProductClockDiscountedOccupationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:49:26.269042+00:00
-- url     : https://prove2.me/submissions/6f6fa89c-b5f6-4cea-9043-9de3dc29514d

import Mathlib
import Theorems.hex_14.hex_1c.Thm_Kyprianou_Ch04_exercise46ExponentialDensityLaplaceV1
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : Real) (hq : 0 < q) :
    ∃ Q : Measure (Ω × NNReal), IsProbabilityMeasure Q ∧
      Measure.map Prod.fst Q = P ∧
      (∀ t : NNReal, Q {z | t < z.2} = ENNReal.ofReal (Real.exp (-q * (t:Real)))) ∧
      (∀ (A : Set Ω) (B : Set NNReal), MeasurableSet A → MeasurableSet B →
        Q (A ×ˢ B) = P A * Q {z | z.2 ∈ B}) ∧
      (∀ K : Ω × NNReal → ENNReal, Measurable K →
        (∫⁻ z, K z ∂Q) = ENNReal.ofReal q *
          (∫⁻ w : Ω, ∫⁻ t : Real in Ioi 0,
             ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t) ∂volume ∂P)) := by
  let g (t : Real) := ENNReal.ofReal (q * Real.exp (-q*t))
  have hg : Measurable g := by dsimp [g]; fun_prop
  let R := ((volume : Measure Real).restrict (Ioi 0)).withDensity g
  have hR : IsProbabilityMeasure R := by
    constructor
    have h := Kyprianou.Ch04.exercise46ExponentialDensityLaplaceV1 q q 0 hq.le hq le_rfl
    simpa [R,g,ne_of_gt hq] using h
  letI : IsProbabilityMeasure R := hR
  let E := R.map Real.toNNReal
  letI : IsProbabilityMeasure E := Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  have hE (t : NNReal) : E (Ioi t) = ENNReal.ofReal (Real.exp (-q*(t:Real))) := by
    have hp : Real.toNNReal ⁻¹' Ioi t = Ioi (t:Real) := by
      ext x
      exact Real.lt_toNNReal_iff_coe_lt
    rw [show E = _ from rfl,Measure.map_apply measurable_real_toNNReal measurableSet_Ioi,hp]
    change (((volume : Measure Real).restrict (Ioi 0)).withDensity g) (Ioi (t:Real)) = _
    rw [withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi t.coe_nonneg)]
    have he : g = fun s => ENNReal.ofReal q * ENNReal.ofReal (Real.exp (-q*s)) := by
      funext x
      exact ENNReal.ofReal_mul hq.le
    rw [he,lintegral_const_mul _ (by fun_prop),
      AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi q (t:Real) hq,
      ← ENNReal.ofReal_mul hq.le]
    congr 1
    field_simp [ne_of_gt hq]
  let Q := P.prod E
  have hQ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  refine ⟨Q,hQ,?_,?_,?_,?_⟩
  · simp [Q,Measure.map_fst_prod]
  · intro t
    have he : {z : Ω × NNReal | t < z.2} = (univ : Set Ω) ×ˢ Ioi t := by ext z; simp
    rw [he,show Q = P.prod E from rfl,Measure.prod_prod,measure_univ,one_mul,hE]
  · intro A B _ _
    have he : {z : Ω × NNReal | z.2 ∈ B} = (univ : Set Ω) ×ˢ B := by ext z; simp
    rw [he,show Q = P.prod E from rfl,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]
  · intro K hK
    rw [show Q = P.prod E from rfl,lintegral_prod _ hK.aemeasurable]
    have he (w : Ω) : (∫⁻ e : NNReal, K (w,e) ∂E) =
        ENNReal.ofReal q * ∫⁻ t : Real in Ioi 0,
          ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t) ∂volume := by
      have hKw : Measurable (fun e : NNReal => K (w,e)) :=
        hK.comp (measurable_const.prodMk measurable_id)
      have hKwt : Measurable (fun t : Real => K (w,Real.toNNReal t)) :=
        hKw.comp measurable_real_toNNReal
      rw [show E = _ from rfl,lintegral_map hKw measurable_real_toNNReal,
        show R = _ from rfl,lintegral_withDensity_eq_lintegral_mul _ hg hKwt]
      have heq : (fun t : Real => (g * fun t => K (w,Real.toNNReal t)) t) =
          fun t => ENNReal.ofReal q * (ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t)) := by
        funext t
        simp only [Pi.mul_apply,g,ENNReal.ofReal_mul hq.le,mul_assoc]
      rw [heq]
      have hm : Measurable (fun t : Real => ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t)) :=
        ((by fun_prop : Measurable (fun t : Real => ENNReal.ofReal (Real.exp (-q*t)))).mul hKwt)
      exact lintegral_const_mul _ hm
    simp_rw [he]
    have hm : Measurable (fun w : Ω => ∫⁻ t : Real in Ioi 0,
        ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t) ∂volume) := by
      apply Measurable.lintegral_prod_right
      exact ((by fun_prop : Measurable (fun p : Ω × Real => ENNReal.ofReal
        (Real.exp (-q*p.2))))).mul (hK.comp (measurable_fst.prodMk
          (measurable_real_toNNReal.comp measurable_snd)))
    rw [lintegral_const_mul _ hm]
