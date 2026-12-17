-- Prove2me | solution 1 for DownstreamSwap.partition_bias_forecaster
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:19:42.084502+00:00
-- url     : https://prove2.me/submissions/50b96363-1a21-41a2-af28-8d72ce413e91

import Theorems.hex_36.hex_c8.Thm_DownstreamSwap_grid_net
import Theorems.hex_0d.hex_25.Thm_DownstreamSwap_partition_loss
import Theorems.hex_74.hex_4f.Thm_DownstreamSwap_finite_loss_forecaster
import Theorems.hex_d1.hex_8e.Thm_DownstreamSwap_lemma_6
open DownstreamSwap MeasureTheory ProbabilityTheory

private lemma numerical {d k T : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (ht : 2 ≤ T)
    {D : ℕ} (hD : 0 < D) (hcard : D ≤ (T^d * k^2)^(k*(d+1))) :
    min (T:ℝ) (8 * Real.sqrt (T * Real.log (((2*(d:ℝ))^k * D)/(1/(T:ℝ)^(2*d))))+1)
      ≤ 33 * d * Real.sqrt (k * T * Real.log T) := by
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht2 : 2 ≤ (T:ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (T:ℝ) := by linarith
  have hd0 : 0 < (d:ℝ) := by linarith
  have hk0 : 0 < (k:ℝ) := by linarith
  have hlog : 1/2 ≤ Real.log T :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) ht2)
  have hr : 1 ≤ Real.sqrt (k*T*Real.log T) := by
    apply Real.le_sqrt_of_sq_le
    calc
      (1:ℝ)^2 = 1 * 2 * (1/2) := by norm_num
      _ ≤ _ := by gcongr
  by_cases hkt : k ≤ T
  · have hklog := Real.log_le_log hk0 (show (k:ℝ) ≤ T by exact_mod_cast hkt)
    have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
    have hcard' : (D:ℝ) ≤ ((T:ℝ)^d * (k:ℝ)^2)^(k*(d+1)) := by exact_mod_cast hcard
    have hc := Real.log_le_log hD' hcard'
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hc
    push_cast at hc
    have hlogd : Real.log (2*d) ≤ 4 * d^2 * Real.log T := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 2*(d:ℝ) by positivity)
      nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (sub_nonneg.mpr hlog),sq_nonneg ((d:ℝ)-1)]
    have hl : Real.log (((2*(d:ℝ))^k * D)/(1/(T:ℝ)^(2*d))) ≤ 16 * d^2 * (k*Real.log T) := by
      rw [Real.log_div (by positivity) (by positivity), one_div, Real.log_inv, Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      have hpoly : ((k:ℝ)*(d+1))*(d+2)+2*d ≤ 12*d^2*k := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (show 0 ≤ (k:ℝ)*d by positivity),
          mul_nonneg (sub_nonneg.mpr hd1) hk0.le, mul_nonneg (sub_nonneg.mpr hk1) hd0.le]
      nlinarith [mul_le_mul_of_nonneg_left hlogd hk0.le,
        mul_le_mul_of_nonneg_left hklog (show 0 ≤ 2*(k:ℝ)*(d+1) by positivity),
        mul_le_mul_of_nonneg_right hpoly (show 0 ≤ Real.log T by linarith)]
    apply (min_le_right _ _).trans
    have hs : Real.sqrt (T * Real.log (((2*(d:ℝ))^k * D)/(1/(T:ℝ)^(2*d)))) ≤
        4*d*Real.sqrt (k*T*Real.log T) := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      rw [mul_pow (4 * (d:ℝ)) _ 2, Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)*T*Real.log T)]
      nlinarith [mul_le_mul_of_nonneg_left hl ht0.le]
    nlinarith [mul_le_mul_of_nonneg_left hr hd0.le]
  · apply (min_le_left _ _).trans
    have htk : (T:ℝ) ≤ k := by exact_mod_cast (by omega : T ≤ k)
    have hl : (T:ℝ)/2 ≤ Real.sqrt (k*T*Real.log T) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (k:ℝ)*T by positivity),
        mul_le_mul_of_nonneg_right htk ht0.le]
    nlinarith [mul_le_mul_of_nonneg_right hd1 (Real.sqrt_nonneg ((k:ℝ)*T*Real.log T))]

theorem solution :
    ∃ b : ℝ, 0 < b ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) [NeZero k] (T : ℕ), 1 ≤ T →
      ∀ C : Set (Fin d → ℝ), C.Nonempty → Convex ℝ C → IsCompact C → C ⊆ cube d →
      ∃ P : Finset (Fin d → ℝ), (↑P : Set _) ⊆ C ∧
      ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
        law F A T {π | ¬ ((∀ t, (π t).1 ∈ P ∧ (π t).2 ∈ C) ∧
          ∀ ρ ∈ realizablePartitions C P k, totalBias π ρ ≤
            b * d * Real.sqrt (k * T * Real.log T))} ≤
          ENNReal.ofReal (1 / (T : ℝ) ^ (2 * d)) := by
  classical
  refine ⟨33, by norm_num, ?_⟩
  intro d hd k hk T hT C hC hc hcomp hcube
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨P,hnet,hcard⟩ := grid_net d T hT C hC hcube
  refine ⟨P, hnet.1, ?_⟩
  by_cases ht : 2 ≤ T
  · let δ := 1/(T:ℝ)^(2*d)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ' : δ < 1 := by
      apply (div_lt_one (by positivity : 0 < (T:ℝ)^(2*d))).2
      apply one_lt_pow₀ (by exact_mod_cast (show 1 < T by omega)) (by omega)
    obtain ⟨F,hF,h⟩ := finite_loss_forecaster d k T ht C hC hc hcomp hcube P hnet δ hδ hδ'
    refine ⟨F,hF,?_⟩
    intro A hA
    refine le_trans (measure_mono ?_) (h A hA)
    intro π hbad hgood
    obtain ⟨hp,hy,hl⟩ := hgood
    apply hbad
    refine ⟨fun t => ⟨hp t,hy t⟩,?_⟩
    intro ρ hρ
    have h := (partition_loss π hp ρ _).2 (hl ρ hρ)
    apply h.trans
    have hP : 1 ≤ P.card := by
      obtain ⟨x,hx⟩ := hC
      obtain ⟨z,hz,-⟩ := hnet.2 x hx
      exact Finset.card_pos.mpr ⟨z,hz⟩
    have hh := lemma_6 d k C hc hcomp hcube P hnet.1
    apply numerical hd (Nat.pos_of_ne_zero (NeZero.ne k)) ht (Finset.card_pos.mpr ⟨ρ,hρ⟩)
    calc
      _ ≤ _ := hh.1.trans (hh.2 hP)
      _ ≤ _ := by gcongr
  · have ht1 : T = 1 := by omega
    subst T
    obtain ⟨x,hx⟩ := hC
    let F : Strategy d := fun _ => Kernel.const _ (Measure.dirac x)
    have hF : IsStrategyIn C F := by
      intro t
      refine ⟨inferInstanceAs (IsMarkovKernel (Kernel.const _ (Measure.dirac x))),?_⟩
      intro h
      simp [F, Measure.dirac_apply' _ hcomp.isClosed.measurableSet.compl, hx]
    refine ⟨F,hF,?_⟩
    intro A hA
    haveI := (hF 0).1
    haveI := (hA 0).1
    haveI : IsProbabilityMeasure (law F A 0) := by unfold law; infer_instance
    haveI : IsProbabilityMeasure (law F A 1) :=
      Measure.isProbabilityMeasure_map (measurable_append 0).aemeasurable
    simp only [Nat.cast_one, one_pow, div_one, ENNReal.ofReal_one]
    exact prob_le_one
