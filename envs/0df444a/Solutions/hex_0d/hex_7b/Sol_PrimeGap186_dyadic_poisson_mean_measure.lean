-- Prove2me | solution 1 for PrimeGap186.dyadic_poisson_mean_measure
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:47:14.410549+00:00
-- url     : https://prove2.me/submissions/c5824ca7-13e2-4055-b51f-2c4f211a7f6e

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_d1.hex_d1.Thm_PrimeGap186_finite_poisson_mark_insertion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
open Set PrimeGap186
namespace PrimeGap186.BandMean
abbrev A := FiniteMeasure ℝ
lemma liftMeas {Ω : Type} [MeasurableSpace Ω] (f : Ω → A)
    (hf : Measurable (fun x => (f x : Measure ℝ))) : Measurable f :=
  hf.subtype_mk (p := fun m => IsFiniteMeasure m) (h := fun x => (f x).property)
def mark (u : ℝ) : A := by
  let atom : FiniteMeasure ℝ := ⟨Measure.dirac u, inferInstance⟩
  exact u.toNNReal • atom
lemma markMeas : Measurable mark := by
  apply liftMeas
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun u : ℝ => ENNReal.ofReal u * Measure.dirac u s)
  exact measurable_id.ennreal_ofReal.mul ((Measure.measurable_coe hs).comp Measure.measurable_dirac)
lemma madd {Ω : Type} [MeasurableSpace Ω] {f g : Ω → A}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x + g x) := by
  apply liftMeas
  exact (measurable_subtype_coe.comp hf).add (measurable_subtype_coe.comp hg)
lemma empMeas (n : ℕ) : Measurable (weightedEmpirical n) := by
  change Measurable (fun x : Fin n → ℝ => ∑ i, mark (x i))
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact madd (markMeas.comp (measurable_pi_apply i)) ih
def pick (n : ℕ) (x : ℕ → ℝ) (i : Fin n) := x i.val
lemma pick_meas (n : ℕ) : Measurable (pick n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val
def draw (p : ℕ × (ℕ → ℝ)) := weightedEmpirical p.1 (pick p.1 p.2)
lemma drawMeas : Measurable draw :=
  measurable_from_prod_countable_right (fun n => (empMeas n).comp (pick_meas n))

end PrimeGap186.BandMean
open PrimeGap186.BandMean
theorem solution (ζ : ℝ) (i : ℤ) :
    let P := finitePoissonLaw (cappedDyadicIntensity ζ i)
    IsProbabilityMeasure P ∧ ∀ S : Set ℝ, MeasurableSet S →
      (∫⁻ a, (a : Measure ℝ) S ∂P) =
        volume (S ∩ (Ioc ((2:ℝ)^i) ((2:ℝ)^(i+1)) ∩ Ioc 0 ζ)) := by
  intro P
  let μ := cappedDyadicIntensity ζ i
  haveI hp : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (Measure.map draw ((poissonMeasure μ.mass).prod
      (Measure.infinitePi (fun _ : ℕ => (μ.normalize : Measure ℝ)))))
    exact Measure.isProbabilityMeasure_map drawMeas.aemeasurable
  refine ⟨hp,?_⟩
  intro S hs
  have h := finite_poisson_mark_insertion μ S hs (fun _ => 1) measurable_const
  simp only [mul_one] at h
  refine h.trans ?_
  change (∫⁻ _a, (∫⁻ u, (weightedEmpirical 1 (fun _ => u) : Measure ℝ) S ∂(μ : Measure ℝ)) ∂P) = _
  rw [lintegral_const,measure_univ,mul_one]
  let D := Ioc ((2:ℝ)^i) ((2:ℝ)^(i+1)) ∩ Ioc 0 ζ
  have hd : MeasurableSet D := measurableSet_Ioc.inter measurableSet_Ioc
  have hm : (μ : Measure ℝ) = (volume.restrict D).withDensity (fun u : ℝ => ENNReal.ofReal (1/u)) := by
    change (((volume.restrict (Ioc 0 ζ)).withDensity (fun u : ℝ => ENNReal.ofReal (1/u))).restrict
      (Ioc ((2:ℝ)^i) ((2:ℝ)^(i+1)))) = _
    rw [restrict_withDensity measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc]
  rw [hm,lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (show Measurable (fun u : ℝ => ENNReal.ofReal (1/u)) by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  trans ∫⁻ u, S.indicator (fun _ => (1:ℝ≥0∞)) u ∂volume.restrict D
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hd] with u hu
    have pos : 0 < u := hu.2.1
    have he : weightedEmpirical 1 (fun _ => u) = mark u := by
      change (∑ _i : Fin 1, mark u) = _
      simp
    change ENNReal.ofReal (1/u) * (weightedEmpirical 1 (fun _ => u) : Measure ℝ) S = _
    rw [he]
    change ENNReal.ofReal (1/u) * (ENNReal.ofReal u * Measure.dirac u S) = _
    rw [Measure.dirac_apply' _ hs,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      one_div,inv_mul_cancel₀ pos.ne', ENNReal.ofReal_one,one_mul] <;> rfl
  · rw [lintegral_indicator hs,setLIntegral_one,Measure.restrict_apply hs]
