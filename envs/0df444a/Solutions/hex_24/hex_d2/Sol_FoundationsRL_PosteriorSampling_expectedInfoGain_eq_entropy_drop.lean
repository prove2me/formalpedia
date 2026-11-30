-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.expectedInfoGain_eq_entropy_drop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:00:48.79832+00:00
-- url     : https://prove2.me/submissions/a4ac103d-49c8-44f9-8357-f2af34e4ac7a

import Mathlib
import Definitions.hex_67.hex_a5.Def_FoundationsRL_PosteriorSampling_infoGain
import Definitions.hex_19.hex_4b.Def_FoundationsRL_PosteriorSampling_condEnt
import Theorems.hex_6a.hex_c0.Thm_FoundationsRL_PosteriorSampling_roundLaw_select_posterior
import Theorems.hex_81.hex_48.Thm_FoundationsRL_PosteriorSampling_roundLaw_chain
import Theorems.hex_65.hex_6a.Thm_FoundationsRL_PosteriorSampling_histLaw_succ_eq

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
namespace PSI

lemma ac_fin {A : ℕ} (P Q : Measure (Fin A)) (h : ∀ a, Q {a} = 0 → P {a} = 0) : P ≪ Q := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  rw [← Set.biUnion_of_singleton s]
  refine (measure_biUnion_null_iff s.to_countable).2 fun a ha => h a ?_
  exact measure_mono_null (Set.singleton_subset_iff.2 ha) hs

lemma rnDeriv_fin {A : ℕ} (P Q : Measure (Fin A)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (a : Fin A) (ha : Q {a} ≠ 0) : P.rnDeriv Q a = P {a} / Q {a} := by
  have h1 := Measure.setLIntegral_rnDeriv hPQ {a}
  rw [lintegral_singleton] at h1
  rw [← h1, ENNReal.mul_div_cancel_right ha (measure_ne_top Q _)]

/-- KL divergence on `Fin A` as a finite sum. -/
lemma klDiv_fin {A : ℕ} (P Q : Measure (Fin A)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ a, Q {a} = 0 → P {a} = 0) :
    klDiv P Q = ENNReal.ofReal (∑ a, ((P {a}).toReal * Real.log (P {a}).toReal -
      (P {a}).toReal * Real.log (Q {a}).toReal)) ∧
    0 ≤ ∑ a, ((P {a}).toReal * Real.log (P {a}).toReal -
      (P {a}).toReal * Real.log (Q {a}).toReal) := by
  have hac := ac_fin P Q h
  have hint : Integrable (llr P Q) P := Integrable.of_finite
  have hsum : ∫ x, llr P Q x ∂P = ∑ a, ((P {a}).toReal * Real.log (P {a}).toReal -
      (P {a}).toReal * Real.log (Q {a}).toReal) := by
    rw [integral_fintype hint]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [measureReal_def, smul_eq_mul, llr]
    by_cases hP : P {a} = 0
    · simp [hP]
    · have hQ : Q {a} ≠ 0 := fun hq => hP (h a hq)
      rw [rnDeriv_fin P Q hac a hQ, ENNReal.toReal_div, Real.log_div]
      · ring
      · exact ENNReal.toReal_ne_zero.2 ⟨hP, measure_ne_top _ _⟩
      · exact ENNReal.toReal_ne_zero.2 ⟨hQ, measure_ne_top _ _⟩
  have hu : Q.real Set.univ - P.real Set.univ = 0 := by simp
  have h0 := integral_llr_add_sub_measure_univ_nonneg hac hint
  rw [add_sub_assoc, hu, add_zero, hsum] at h0
  refine ⟨?_, h0⟩
  rw [klDiv_of_ac_of_integrable hac hint, add_sub_assoc, hu, add_zero, hsum]

open FoundationsRL.PosteriorSampling

section
variable {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
  (sel : OptimalSelection A) (π : BanditPolicy A)

lemma optPost_apply (n : ℕ) (h : BanditHistory A n) (a : Fin A) :
    optPosterior μ sel π n h {a} = posterior μ sel π n h {w | w.1 = a} := by
  rw [optPosterior, Measure.map_apply measurable_fst (measurableSet_singleton a)]; rfl

instance optPost_prob (n : ℕ) (h : BanditHistory A n) :
    IsProbabilityMeasure (optPosterior μ sel π n h) := by
  rw [optPosterior]; exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

lemma measurable_optPost (n : ℕ) (a : Fin A) :
    Measurable (fun h => optPosterior μ sel π n h {a}) := by
  simp_rw [optPost_apply]
  exact (posterior μ sel π n).measurable_coe (measurable_fst (measurableSet_singleton a))

lemma toReal_le_one' (P : Measure (Fin A)) [IsProbabilityMeasure P] (a : Fin A) :
    (P {a}).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans ENNReal.ofReal_one.symm.le)

lemma negMulLog_bd (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : ‖Real.negMulLog x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg h0 h1)]
  linarith [Real.negMulLog_le_one_sub_self h0]

lemma shannonEnt_nonneg' (P : Measure (Fin A)) [IsProbabilityMeasure P] : 0 ≤ shannonEnt P :=
  Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_le_one' P a)

lemma shannonEnt_bd (P : Measure (Fin A)) [IsProbabilityMeasure P] : ‖shannonEnt P‖ ≤ A := by
  rw [Real.norm_eq_abs, abs_of_nonneg (shannonEnt_nonneg' P)]
  calc shannonEnt P ≤ ∑ _a : Fin A, (1 : ℝ) := Finset.sum_le_sum fun a _ =>
        (le_abs_self _).trans (negMulLog_bd _ ENNReal.toReal_nonneg (toReal_le_one' P a))
    _ = A := by simp

lemma measurable_ent (n : ℕ) : Measurable (fun h => shannonEnt (optPosterior μ sel π n h)) := by
  unfold shannonEnt
  exact Finset.measurable_sum _ fun a _ =>
    Real.continuous_negMulLog.measurable.comp (measurable_optPost μ sel π n a).ennreal_toReal

lemma measurable_app (t : ℕ) (h : BanditHistory A t) :
    Measurable (fun z : RoundOutcome A => appendRound h (z.1, z.2.1)) :=
  measurable_appendRound.comp (measurable_const.prodMk (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd)))

lemma tower (t : ℕ) : ∀ᵐ h ∂histLaw μ π t, ∀ a, optPosterior μ sel π t h {a} =
    ∫⁻ z, optPosterior μ sel π (t + 1) (appendRound h (z.1, z.2.1)) {a} ∂roundLaw μ sel π t h := by
  filter_upwards [roundLaw_select_posterior μ sel π t, roundLaw_chain μ sel π t] with h hs hc a
  have hB : MeasurableSet {w : Fin A × (Fin A → ℝ) | w.1 = a} :=
    measurable_fst (measurableSet_singleton a)
  have e1 : optPosterior μ sel π t h {a} = roundLaw μ sel π t h {z | z.2.2.1 = a} := by
    have := congrArg (fun m => m (Set.univ ×ˢ {w : Fin A × (Fin A → ℝ) | w.1 = a})) hs
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod hB), Measure.prod_prod,
      measure_univ, one_mul] at this
    rw [optPost_apply, ← this]
    congr 1; ext z; simp
  have e2 : roundLaw μ sel π t h {z | z.2.2.1 = a} =
      ∫⁻ z, optPosterior μ sel π (t + 1) (appendRound h (z.1, z.2.1)) {a} ∂roundLaw μ sel π t h := by
    have := congrArg (fun m => m (Set.univ ×ˢ {w : Fin A × (Fin A → ℝ) | w.1 = a})) hc
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod hB),
      Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ,
      lintegral_map (Kernel.measurable_coe _ hB) (by fun_prop)] at this
    have e3 : (fun z : RoundOutcome A => ((z.1, z.2.1), z.2.2)) ⁻¹'
        (Set.univ ×ˢ {w : Fin A × (Fin A → ℝ) | w.1 = a}) = {z | z.2.2.1 = a} := by
      ext z; simp
    rw [e3] at this
    rw [this]
    congr 1; funext z
    rw [Kernel.comap_apply, optPost_apply]
  rw [e1, e2]

lemma infoGain_at (t : ℕ) (h : BanditHistory A t) (hT : ∀ a, optPosterior μ sel π t h {a} =
    ∫⁻ z, optPosterior μ sel π (t + 1) (appendRound h (z.1, z.2.1)) {a} ∂roundLaw μ sel π t h) :
    posteriorInfoGain μ sel π t h = ENNReal.ofReal (shannonEnt (optPosterior μ sel π t h) -
      ∫ z, shannonEnt (optPosterior μ sel π (t + 1) (appendRound h (z.1, z.2.1)))
        ∂roundLaw μ sel π t h) ∧
    0 ≤ shannonEnt (optPosterior μ sel π t h) -
      ∫ z, shannonEnt (optPosterior μ sel π (t + 1) (appendRound h (z.1, z.2.1)))
        ∂roundLaw μ sel π t h := by
  set Q := optPosterior μ sel π t h with hQ
  set P : RoundOutcome A → Measure (Fin A) :=
    fun z => optPosterior μ sel π (t + 1) (appendRound h (z.1, z.2.1)) with hP
  set ρ := roundLaw μ sel π t h with hRL
  have hPm : ∀ a, Measurable fun z => P z {a} := fun a =>
    (measurable_optPost μ sel π (t + 1) a).comp (measurable_app t h)
  have hxm : ∀ a, Measurable fun z => (P z {a}).toReal := fun a => (hPm a).ennreal_toReal
  have hac : ∀ᵐ z ∂ρ, ∀ a, Q {a} = 0 → P z {a} = 0 := by
    rw [ae_all_iff]; intro a
    by_cases hq : Q {a} = 0
    · have h0 := hT a
      rw [hq] at h0
      have := (lintegral_eq_zero_iff (hPm a)).1 h0.symm
      filter_upwards [this] with z hz _
      exact hz
    · exact ae_of_all _ fun z h' => absurd h' hq
  set c : Fin A → ℝ := fun a => Real.log (Q {a}).toReal with hc
  set D : RoundOutcome A → ℝ := fun z => ∑ a, ((P z {a}).toReal * Real.log (P z {a}).toReal -
      (P z {a}).toReal * Real.log (Q {a}).toReal) with hD
  have hkl : ∀ᵐ z ∂ρ, klDiv (P z) Q = ENNReal.ofReal (D z) ∧ 0 ≤ D z := by
    filter_upwards [hac] with z hz
    exact klDiv_fin (P z) Q hz
  have hxint : ∀ a, Integrable (fun z => (P z {a}).toReal) ρ := fun a =>
    Integrable.of_bound (hxm a).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact toReal_le_one' _ a)
  have hnint : ∀ a, Integrable (fun z => Real.negMulLog (P z {a}).toReal) ρ := fun a =>
    Integrable.of_bound (Real.continuous_negMulLog.measurable.comp (hxm a)).aestronglyMeasurable 1
      (ae_of_all _ fun z => negMulLog_bd _ ENNReal.toReal_nonneg (toReal_le_one' _ a))
  have hEint : Integrable (fun z => shannonEnt (P z)) ρ := by
    unfold shannonEnt; exact integrable_finsetSum _ fun a _ => hnint a
  have hDeq : D = fun z => -shannonEnt (P z) - ∑ a, c a * (P z {a}).toReal := by
    funext z
    simp only [hD, shannonEnt, hc, Real.negMulLog, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hDint : Integrable D ρ := by
    rw [hDeq]
    exact hEint.neg.sub (integrable_finsetSum _ fun a _ => (hxint a).const_mul _)
  have hxi : ∀ a, ∫ z, (P z {a}).toReal ∂ρ = (Q {a}).toReal := by
    intro a
    rw [integral_toReal (hPm a).aemeasurable (ae_of_all _ fun z => measure_lt_top _ _), hT a]
  have hIntD : ∫ z, D z ∂ρ = shannonEnt Q - ∫ z, shannonEnt (P z) ∂ρ := by
    rw [hDeq]; dsimp only
    rw [integral_sub (f := fun z => -shannonEnt (P z)) hEint.neg (integrable_finsetSum _ fun a _ => (hxint a).const_mul _),
      integral_neg, integral_finsetSum _ fun a _ => (hxint a).const_mul _]
    simp_rw [integral_const_mul, hxi]
    simp only [shannonEnt, hc, Real.negMulLog]
    have : ∀ a, Real.log (Q {a}).toReal * (Q {a}).toReal = -(-(Q {a}).toReal * Real.log (Q {a}).toReal) :=
      fun a => by ring
    simp_rw [this, Finset.sum_neg_distrib]
    ring
  have hDnn : 0 ≤ᵐ[ρ] D := by filter_upwards [hkl] with z hz; exact hz.2
  have hgain : posteriorInfoGain μ sel π t h = ∫⁻ z, klDiv (P z) Q ∂ρ := rfl
  rw [← hIntD]
  refine ⟨?_, integral_nonneg_of_ae hDnn⟩
  rw [hgain, ofReal_integral_eq_lintegral_ofReal hDint hDnn]
  exact lintegral_congr_ae (by filter_upwards [hkl] with z hz; exact hz.1)

end
end PSI

open FoundationsRL.PosteriorSampling PSI in
theorem solution {A : ℕ} [NeZero A]
    (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A)
    (π : BanditPolicy A) (t : ℕ) :
    expectedInfoGain μ sel π t ≠ ⊤ ∧
      (expectedInfoGain μ sel π t).toReal = condEnt μ sel π t - condEnt μ sel π (t + 1) := by
  set g : BanditHistory A t × RoundOutcome A → ℝ :=
    fun x => shannonEnt (optPosterior μ sel π (t + 1) (appendRound x.1 (x.2.1, x.2.2.1))) with hg
  have happ : Measurable fun x : BanditHistory A t × RoundOutcome A =>
      appendRound x.1 (x.2.1, x.2.2.1) :=
    measurable_appendRound.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd |>.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hgm : Measurable g := (measurable_ent μ sel π (t + 1)).comp happ
  have hgint : Integrable g (histLaw μ π t ⊗ₘ roundLaw μ sel π t) :=
    Integrable.of_bound hgm.aestronglyMeasurable A (ae_of_all _ fun x => shannonEnt_bd _)
  set F : BanditHistory A t → ℝ := fun h => ∫ z, g (h, z) ∂roundLaw μ sel π t h with hF
  have hFm : StronglyMeasurable F :=
    StronglyMeasurable.integral_kernel_prod_right (f := fun h z => g (h, z)) hgm.stronglyMeasurable
  have hFint : Integrable F (histLaw μ π t) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable A (ae_of_all _ fun h => ?_)
    have := norm_integral_le_of_norm_le_const (μ := roundLaw μ sel π t h) (f := fun z => g (h, z))
      (C := A) (ae_of_all _ fun z => shannonEnt_bd _)
    simpa using this
  set G : BanditHistory A t → ℝ := fun h => shannonEnt (optPosterior μ sel π t h) - F h with hG
  have hEm := measurable_ent μ sel π t
  have hGint : Integrable G (histLaw μ π t) :=
    (Integrable.of_bound hEm.aestronglyMeasurable A (ae_of_all _ fun h => shannonEnt_bd _)).sub hFint
  have hae : ∀ᵐ h ∂histLaw μ π t, posteriorInfoGain μ sel π t h = ENNReal.ofReal (G h) ∧ 0 ≤ G h := by
    filter_upwards [tower μ sel π t] with h hT
    exact infoGain_at μ sel π t h hT
  have hE : expectedInfoGain μ sel π t = ENNReal.ofReal (∫ h, G h ∂histLaw μ π t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hGint (by filter_upwards [hae] with h hh; exact hh.2)]
    exact lintegral_congr_ae (by filter_upwards [hae] with h hh; exact hh.1)
  have hC : condEnt μ sel π (t + 1) = ∫ h, F h ∂histLaw μ π t := by
    unfold condEnt
    rw [histLaw_succ_eq μ sel π t, integral_map happ.aemeasurable
      (measurable_ent μ sel π (t + 1)).aestronglyMeasurable, Measure.integral_compProd hgint]
  refine ⟨by rw [hE]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hE, ENNReal.toReal_ofReal (integral_nonneg_of_ae (by filter_upwards [hae] with h hh; exact hh.2)),
    hC, hG, integral_sub (Integrable.of_bound hEm.aestronglyMeasurable A
      (ae_of_all _ fun h => shannonEnt_bd _)) hFint]
  rfl
