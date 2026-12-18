-- Prove2me | solution 1 for ExplainInfoDesign.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:10:41.913314+00:00
-- url     : https://prove2.me/submissions/89ecf56d-f64a-4f59-89a6-aea78dfb850e

import Mathlib
import Theorems.hex_eb.hex_fa.Thm_ExplainInfoDesign_theorem_4_1_lower
import Theorems.hex_2f.hex_c5.Thm_ExplainInfoDesign_lemma_4_6
open MeasureTheory Set ExplainInfoDesign

namespace GLHelp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]

lemma sig_le_one {K : ℕ} (π : Scheme E K) (s : Fin K) (θ : E) : π.sig s θ ≤ 1 := by
  have h := π.sum_sig θ
  rw [← h]
  exact Finset.single_le_sum (f := fun i => π.sig i θ) (fun i _ => π.sig_nonneg i θ)
    (Finset.mem_univ s)

lemma sig_integrable {K : ℕ} (F : Measure E) [IsFiniteMeasure F] (π : Scheme E K) (s : Fin K) :
    Integrable (π.sig s) F := by
  refine (integrable_const (1 : ℝ)).mono' (π.measurable_sig s).aestronglyMeasurable
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [π.sig_nonneg s θ], sig_le_one π s θ⟩

lemma sigProb_nonneg {K : ℕ} (F : Measure E) (π : Scheme E K) (s : Fin K) :
    0 ≤ sigProb F π s := integral_nonneg (π.sig_nonneg s)

lemma sum_sigProb {K : ℕ} (F : Measure E) [IsProbabilityMeasure F] (π : Scheme E K) :
    ∑ s, sigProb F π s = 1 := by
  unfold sigProb
  rw [← integral_finsetSum _ (fun s _ => sig_integrable F π s)]
  simp [π.sum_sig]

lemma postMean_mem [FiniteDimensional ℝ E] {K : ℕ} (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) [IsFiniteMeasure F] (hF : F Θᶜ = 0) (π : Scheme E K) (s : Fin K)
    (hp : 0 < sigProb F π s) : postMean F π s ∈ Θ := by
  set f : E → NNReal := fun θ => Real.toNNReal (π.sig s θ) with hf
  have hfm : Measurable f := (π.measurable_sig s).real_toNNReal
  set μ : Measure E := F.withDensity (fun θ => (f θ : ENNReal)) with hμ
  have hμfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (sig_integrable F π s).hasFiniteIntegral
  have hint : ∫ θ, θ ∂μ = ∫ θ, π.sig s θ • θ ∂F := by
    rw [hμ, integral_withDensity_eq_integral_smul hfm]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [hf, NNReal.smul_def, Real.coe_toNNReal _ (π.sig_nonneg s θ)]
  have hmass : (μ univ).toReal = sigProb F π s := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold sigProb
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (π.sig_nonneg s))
      (π.measurable_sig s).aestronglyMeasurable]
    congr 1
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0] at hmass
    simp at hmass
    linarith
  have hae : ∀ᵐ θ ∂μ, θ ∈ Θ := by
    rw [hμ, ae_withDensity_iff (by fun_prop)]
    have : ∀ᵐ θ ∂F, θ ∈ Θ := by
      rw [ae_iff]; exact hF
    filter_upwards [this] with θ h _ using h
  have hbdd : ∃ C, ∀ θ ∈ Θ, ‖θ‖ ≤ C := hΘk.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hbdd
  have hiμ : Integrable (fun θ : E => θ) μ := by
    refine Integrable.of_bound (C := C) aestronglyMeasurable_id ?_
    filter_upwards [hae] with θ h using hC θ h
  haveI : NeZero μ := ⟨hμ0⟩
  have := Convex.average_mem hΘc hΘk.isClosed hae hiμ
  rw [average_eq, hint, measureReal_def, hmass] at this
  exact this

lemma expUtil_mem_Icc [FiniteDimensional ℝ E] {K : ℕ} (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) (hP : IsPrior Θ F) (u : E → ℝ) (hu : ∀ x ∈ Θ, u x ∈ Icc (0 : ℝ) 1)
    (π : Scheme E K) : expUtil F u π ∈ Icc (0 : ℝ) 1 := by
  haveI := hP.isProbability
  have hterm : ∀ s, 0 ≤ sigProb F π s * u (postMean F π s) ∧
      sigProb F π s * u (postMean F π s) ≤ sigProb F π s := by
    intro s
    rcases (sigProb_nonneg F π s).eq_or_lt with h | h
    · rw [← h]; simp
    · have hm := hu _ (postMean_mem Θ hΘc hΘk F hP.null_compl π s h)
      exact ⟨mul_nonneg h.le hm.1, by nlinarith [hm.2]⟩
  constructor
  · exact Finset.sum_nonneg fun s _ => (hterm s).1
  · calc expUtil F u π ≤ ∑ s, sigProb F π s := Finset.sum_le_sum fun s _ => (hterm s).2
      _ = 1 := sum_sigProb F π

def constScheme (K : ℕ) (hK : 1 ≤ K) : Scheme E K where
  sig s _ := if s = ⟨0, hK⟩ then 1 else 0
  measurable_sig s := measurable_const
  sig_nonneg s θ := by split_ifs <;> norm_num
  sum_sig θ := by simp

/-- Utility comparison used after `pooling_improvement`. -/
lemma expUtil_le_of_improve {K : ℕ} (F : Measure E) (u : E → ℝ) (π π' : Scheme E K)
    (hmean : ∀ s, 0 < sigProb F π' s → postMean F π' s = postMean F π s)
    (hw : ∑ s, u (postMean F π s) * sigProb F π s ≤ ∑ s, u (postMean F π s) * sigProb F π' s) :
    expUtil F u π ≤ expUtil F u π' := by
  unfold expUtil
  calc ∑ s, sigProb F π s * u (postMean F π s) = ∑ s, u (postMean F π s) * sigProb F π s := by
        simp [mul_comm]
    _ ≤ ∑ s, u (postMean F π s) * sigProb F π' s := hw
    _ = ∑ s, sigProb F π' s * u (postMean F π' s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rcases (sigProb_nonneg F π' s).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [hmean s h, mul_comm]

end GLHelp

lemma unifCube_continuous (m : ℕ) : IsContinuousPrior (cube m) (unifCube m) := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_, ?_⟩
  · simp [unifCube, cube, Real.volume_Icc_pi]
  · show (volume.restrict (cube m)) (cube m)ᶜ = 0
    have hmeas : MeasurableSet (cube m) := measurableSet_Icc
    rw [Measure.restrict_apply hmeas.compl, compl_inter_self, measure_empty]
  · exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  · intro U hU hne
    obtain ⟨x, hxU, hxI⟩ := hne
    have hcl : x ∈ closure (Set.pi univ (fun _ : Fin m => Ioo (0 : ℝ) 1)) := by
      rw [closure_pi_set]
      have : (Set.pi univ fun _ : Fin m => closure (Ioo (0 : ℝ) 1)) = cube m := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact Set.pi_univ_Icc 0 1
      rw [this]; exact hxI
    have hopen : IsOpen (Set.pi univ (fun _ : Fin m => Ioo (0 : ℝ) 1)) :=
      isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
    have hne2 : (U ∩ Set.pi univ (fun _ : Fin m => Ioo (0 : ℝ) 1)).Nonempty :=
      (mem_closure_iff.1 hcl) U hU hxU
    have hpos : 0 < volume (U ∩ Set.pi univ (fun _ : Fin m => Ioo (0 : ℝ) 1)) :=
      (hU.inter hopen).measure_pos _ hne2
    unfold unifCube
    rw [Measure.restrict_apply hU.measurableSet]
    refine lt_of_lt_of_le hpos (measure_mono (inter_subset_inter_right _ ?_))
    intro y hy
    rw [cube, ← Set.pi_univ_Icc]
    exact fun k _ => Ioo_subset_Icc_self (hy k (mem_univ k))

open GLHelp in
theorem solution (m : ℕ) (hm : 1 ≤ m) (u : (Fin m → ℝ) → ℝ) (hu : IsUtility (cube m) u)
    (K : ℕ) (hK : 1 ≤ K) :
    ((K / (1 + 4 ^ m) : ℕ) : ℝ) /
        ((K : ℝ) * 2 ^ m * (3 ^ m - 1) * ((m : ℝ) + 1) ^ (m + 1)) * OPT (unifCube m) u K ≤
      OPTrect (unifCube m) u K := by
  have hF := unifCube_continuous m
  have hcc : Convex ℝ (cube m) := convex_Icc _ _
  have hck : IsCompact (cube m) := isCompact_Icc
  have h41 := theorem_4_1_lower m hm K hK (unifCube m) u hF hu
  set c46 : ℝ := ((K / (1 + 4 ^ m) : ℕ) : ℝ) /
    ((K : ℝ) * 2 ^ m * (3 ^ m - 1) * ((m : ℝ) + 1) ^ m) with hc46
  have h3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have hc46nn : 0 ≤ c46 := by
    rw [hc46]; apply div_nonneg (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ 3 ^ m - 1 := by linarith
    positivity
  have hrect_nn : 0 ≤ OPTrect (unifCube m) u K := by
    unfold OPTrect
    exact Real.iSup_nonneg fun p => (expUtil_mem_Icc (cube m) hcc hck _ hF.1 u hu.mem_Icc p.1).1
  have hbdd : BddAbove (range fun p : {π : Scheme (Fin m → ℝ) K // IsRectangular π} =>
      expUtil (unifCube m) u p.1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (expUtil_mem_Icc (cube m) hcc hck _ hF.1 u hu.mem_Icc p.1).2
  have hconv : c46 * OPTconvex (cube m) (unifCube m) u K ≤ OPTrect (unifCube m) u K := by
    unfold OPTconvex
    rw [Real.mul_iSup_of_nonneg hc46nn]
    refine Real.iSup_le (fun p => ?_) hrect_nn
    obtain ⟨πr, hπr, hle⟩ := lemma_4_6 m hm u hu K p.1 p.2
    exact hle.trans (le_ciSup (f := fun p : {π : Scheme (Fin m → ℝ) K // IsRectangular π} =>
      expUtil (unifCube m) u p.1) hbdd ⟨πr, hπr⟩)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hceq : ((K / (1 + 4 ^ m) : ℕ) : ℝ) /
      ((K : ℝ) * 2 ^ m * (3 ^ m - 1) * ((m : ℝ) + 1) ^ (m + 1)) * ((m : ℝ) + 1) = c46 := by
    rw [hc46, pow_succ]
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    by_cases h31 : (3 : ℝ) ^ m - 1 = 0
    · simp [h31]
    · field_simp
  have hc'nn : 0 ≤ ((K / (1 + 4 ^ m) : ℕ) : ℝ) /
      ((K : ℝ) * 2 ^ m * (3 ^ m - 1) * ((m : ℝ) + 1) ^ (m + 1)) := by
    apply div_nonneg (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ 3 ^ m - 1 := by linarith
    positivity
  calc _ ≤ ((K / (1 + 4 ^ m) : ℕ) : ℝ) /
        ((K : ℝ) * 2 ^ m * (3 ^ m - 1) * ((m : ℝ) + 1) ^ (m + 1)) *
          (((m : ℝ) + 1) * OPTconvex (cube m) (unifCube m) u K) :=
        mul_le_mul_of_nonneg_left h41 hc'nn
    _ = c46 * OPTconvex (cube m) (unifCube m) u K := by rw [← hceq]; ring
    _ ≤ _ := hconv
