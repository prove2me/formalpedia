-- Prove2me | solution 1 for ExPostPrivacy.moment
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:30:05.289483+00:00
-- url     : https://prove2.me/submissions/77c5ab3e-1c0a-4647-a602-88c93e78ad42
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d9.hex_0a.Thm_ExPostPrivacy_tilt
import Theorems.hex_17.hex_bd.Thm_ExPostPrivacy_likelihood
import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal

open ExPostPrivacy
private theorem mo {d : ℕ} (s : Stop d) : Measurable s.observe := by
  have h : Measurable (fun p : ℕ × Trace d => clip p.1 p.2) :=
    measurable_from_prod_countable_right (fun n =>
      measurable_pi_lambda _ (fun i => measurable_pi_apply (min i n)))
  exact s.meas.prodMk (h.comp (s.meas.prodMk measurable_id))

private theorem prob {d : ℕ} (s : Stop d) (μ : Measure (Trace d)) [IsProbabilityMeasure μ]
    (a : Vec d) : IsProbabilityMeasure (s.law μ a) := by
  have hp : IsProbabilityMeasure (shifted μ a) :=
    Measure.isProbabilityMeasure_map
      (show Measurable (fun w : Trace d => fun i => a + w i)
       from measurable_pi_lambda _ (fun i => measurable_const.add (measurable_pi_apply i))).aemeasurable
  exact Measure.isProbabilityMeasure_map (mo s).aemeasurable


theorem solution {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P Q : Measure Y) (c : Y → ℝ) (hc : Measurable c) (u : ℝ)
    (h : BNR P Q c u) (r : ℝ) (hr : 0 < r) :
    P ≪ Q ∧ Q ≪ P ∧ (∀ᵐ y ∂P, 0 ≤ c y ∧ c y ≤ u) ∧
    (∫⁻ y, (P.rnDeriv Q y)^r * ENNReal.ofReal (Real.exp (-(r*(r+1)*c y))) ∂P) ≤ 1 := by
  obtain ⟨m,t,μ,s,k,a,b,f,j,hm,hk,rfl,hd,hf,_,hj,rfl,rfl,hc'⟩ := h
  have hμ := hm.1
  have hu : MeasurableEmbedding f := hf.measurableEmbedding hj.injective
  have ha := prob s μ a
  have hb := prob s μ b
  have hℓ := likelihood t μ hm s a b
  have hom : ∀ᵐ y ∂s.law μ a, c (f y) = 1/(2*t.t y.1) ∧ y.1 ≤ k := by
    unfold Stop.law
    apply (ae_map_iff (mo s).aemeasurable ?_).mpr
    · exact ae_of_all _ (fun w => ⟨hc' w, hk w⟩)
    · exact (measurableSet_eq_fun (hc.comp hf)
        (measurable_const.div (measurable_const.mul
          ((measurable_of_countable t.t).comp measurable_fst)))).inter
        (measurableSet_le measurable_fst measurable_const)
  refine ⟨hu.absolutelyContinuous_map hℓ.1,
    hu.absolutelyContinuous_map (likelihood t μ hm s b a).1, ?_, ?_⟩
  · rw [hu.ae_map_iff]
    filter_upwards [hom] with y hy
    rw [hy.1]
    have ht := t.pos y.1
    have ht' := t.pos k
    exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (t.dec hy.2) (by norm_num))⟩
  · rw [hu.lintegral_map]
    have hv := prob s μ (a + r • (a-b))
    have htilt := congrArg (fun p : Measure (Report m) => p Set.univ) (tilt t μ hm s a b r)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at htilt
    refine (lintegral_mono_ae ?_).trans htilt.le
    have hmap := hu.rnDeriv_map (s.law μ a) (s.law μ b)
    filter_upwards [hℓ.1.ae_le hmap, hℓ.2, hom] with y hy hy' he
    try dsimp only at hy ⊢
    rw [hy, hy', he.1, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have ht := t.pos y.1
    have hcost : r * (r+1) * square (a-b) / (2*t.t y.1) ≤ r * (r+1) * (1/(2*t.t y.1)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
    linarith
