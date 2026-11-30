-- Prove2me | solution 1 for Kyprianou.Ch05.weightedOccupationLintegralGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:57:11.596916+00:00
-- url     : https://prove2.me/submissions/b58afae2-907a-484f-94ae-4538d17ab3e0

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.ConditionalProbability
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Measure E) (W : ℝ → Ω → E) (c : ℝ → ENNReal)
    (hW : ∀ t, AEMeasurable (W t) P)
    (houter : ∀ g : E → ENNReal, Measurable g →
      AEMeasurable (fun t => c t * ∫⁻ w, g (W t w) ∂P) (volume.restrict (Ici (0 : ℝ))))
    (hset : ∀ A : Set E, MeasurableSet A → U A =
      ∫⁻ t in Ici (0 : ℝ), c t * P ((W t) ⁻¹' A) ∂volume)
    (f : E → ENNReal) (hf : Measurable f) :
    (∫⁻ v, f v ∂U) = ∫⁻ t in Ici (0 : ℝ), c t * (∫⁻ w, f (W t w) ∂P) ∂volume := by
  classical
  refine Measurable.ennreal_induction (motive := fun g : E → ENNReal =>
    (∫⁻ v, g v ∂U) = ∫⁻ t in Ici (0 : ℝ), c t * (∫⁻ w, g (W t w) ∂P) ∂volume) ?_ ?_ ?_ hf
  · intro a A hA
    have hinner (t : ℝ) : (∫⁻ w, A.indicator (fun _ => a) (W t w) ∂P) =
        a * P ((W t) ⁻¹' A) := by
      rw [← lintegral_map' (measurable_const.indicator hA).aemeasurable (hW t),
        lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ,
        Measure.map_apply_of_aemeasurable (hW t) hA]
    rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, hset A hA]
    have hOne (t : ℝ) : (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) (W t w) ∂P) = P ((W t) ⁻¹' A) := by
      rw [← lintegral_map' (measurable_const.indicator hA).aemeasurable (hW t),
        lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ,
        Measure.map_apply_of_aemeasurable (hW t) hA, one_mul]
    have hm : AEMeasurable (fun t => c t * P ((W t) ⁻¹' A))
        (volume.restrict (Ici (0 : ℝ))) := by
      simpa only [hOne] using (houter (A.indicator (fun _ => 1)) (measurable_const.indicator hA))
    rw [← lintegral_const_mul'' _ hm]
    apply lintegral_congr
    intro t
    rw [hinner]
    ac_rfl
  · intro g h _ hd hg ihg ihh
    have hsplit (t : ℝ) : (∫⁻ w, (g+h) (W t w) ∂P) =
      (∫⁻ w, g (W t w) ∂P) + (∫⁻ w, h (W t w) ∂P) :=
        lintegral_add_left' (hd.comp_aemeasurable (hW t)) _
    change (∫⁻ v, g v + h v ∂U) = _
    rw [lintegral_add_left' hd.aemeasurable, ihg, ihh, ← lintegral_add_left' (houter g hd)]
    apply lintegral_congr
    intro t
    rw [hsplit, mul_add]
  · intro g hg hmono ih
    have he (t : ℝ) : c t * (∫⁻ w, (⨆ n, g n) (W t w) ∂P) =
        ⨆ n, c t * ∫⁻ w, g n (W t w) ∂P := by
      simp only [iSup_apply]
      have hi : (∫⁻ w, ⨆ n, g n (W t w) ∂P) = ⨆ n, ∫⁻ w, g n (W t w) ∂P := by
        exact lintegral_iSup' (fun n => (hg n).comp_aemeasurable (hW t))
          (Filter.Eventually.of_forall fun w n m hnm => hmono hnm (W t w))
      rw [hi, ENNReal.mul_iSup]
    calc
      (∫⁻ v, (⨆ n, g n v) ∂U) = ⨆ n, ∫⁻ v, g n v ∂U :=
        lintegral_iSup hg hmono
      _ = ⨆ n, ∫⁻ t in Ici (0 : ℝ), c t * (∫⁻ w, g n (W t w) ∂P) ∂volume := iSup_congr ih
      _ = _ := by
        rw [lintegral_congr (fun t => by simpa only [iSup_apply] using he t)]
        refine (lintegral_iSup' (fun n => houter (g n) (hg n)) ?_).symm
        filter_upwards with t n m hnm
        exact mul_le_mul_right (lintegral_mono fun w => hmono hnm (W t w)) _
