-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_upper_cap_stopped_clock_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:26:11.121635+00:00
-- url     : https://prove2.me/submissions/7f35f57f-1104-4ed2-8816-2e7dbe67822d

import Theorems.hex_72.hex_da.Thm_AvramDividend_Classical_upperPassage_stopping_rightCont_filtration
import Theorems.hex_2d.hex_03.Thm_AvramDividend_Classical_ruinTime_stopping_rightCont_filtration
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (x : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    let τ := ruinTime X x D
    let s (n : ℕ) (w : Ω) :=
      (min (min (τ w) (twoSidedExitUpTime X ((n:ℝ)+1) w)) (T:ℝ≥0∞)).toNNReal
    (∀ n, IsStoppingTime 𝓕 (fun w => (s n w : WithTop ℝ≥0))) ∧
    (∀ n w, s n w ≤ T ∧ (s n w:ℝ≥0∞) ≤ τ w ∧ (s n w=0 → τ w=0)) ∧
    (∀ n w t, t < s n w → x+X.X t w ≤ x+(n:ℝ)+1) ∧
    ∀ w, ∀ᶠ n in atTop, s n w=(min (τ w) (T:ℝ≥0∞)).toNNReal := by
  let τ := ruinTime X x D
  let b := fun (n : ℕ) (w : Ω) => twoSidedExitUpTime X ((n:ℝ)+1) w
  let r := fun n w => min (min (τ w) (b n w)) (T:ℝ≥0∞)
  let s := fun n w => (r n w).toNNReal
  have hrT (n : ℕ) (w : Ω) : r n w ≤ (T:ℝ≥0∞) := min_le_right _ _
  have hrfin (n : ℕ) (w : Ω) : r n w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hrT n w)
  have he (n : ℕ) (w : Ω) : (s n w:ℝ≥0∞)=r n w := ENNReal.coe_toNNReal (hrfin n w)
  have hτ : IsStoppingTime 𝓕 τ := by
    have H := ruinTime_stopping_rightCont_filtration X x D hD
    rw [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at H
    exact H
  have hb (n : ℕ) : IsStoppingTime 𝓕 (b n) := by
    have H := upperPassage_stopping_rightCont_filtration X ((n:ℝ)+1)
    rw [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at H
    exact H
  have hB0 (n : ℕ) (w : Ω) : b n w ≠ 0 := by
    have hG : ∀ᶠ t in 𝓝[Ici (0:ℝ≥0)] 0, X.X t w < (n:ℝ)+1 := by
      have hh := (X.rightCont w 0).tendsto
      rw [X.X_zero] at hh
      exact hh.eventually (gt_mem_nhds (by positivity))
    have hG' : ∀ᶠ t in 𝓝 (0:ℝ≥0), X.X t w < (n:ℝ)+1 := by
      have hU : Ici (0:ℝ≥0)=univ := Set.eq_univ_of_forall (fun _ => Set.mem_Ici.mpr zero_le)
      simpa only [hU,nhdsWithin_univ] using hG
    obtain ⟨δ,hδ,hLocal⟩ := Metric.eventually_nhds_iff.mp hG'
    obtain ⟨p,hp,hpδ⟩ := exists_between hδ
    let a : ℝ≥0 := ⟨p,hp.le⟩
    have hLower : (a:ℝ≥0∞) ≤ b n w := by
      unfold b twoSidedExitUpTime
      apply le_iInf; intro t
      apply le_iInf; intro hHit
      apply ENNReal.coe_le_coe.mpr
      by_contra ht
      have H : dist t 0 < δ := by
        change dist (t:ℝ) (0:ℝ) < δ
        rw [Real.dist_eq,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)]
        exact ((NNReal.coe_lt_coe.mpr (not_le.mp ht))).trans hpδ
      exact not_lt_of_ge (hLocal H).le hHit
    intro h
    rw [h] at hLower
    exact (not_le_of_gt (show (0:ℝ≥0∞)<a by exact_mod_cast hp)) hLower
  refine ⟨?_ ,?_ ,?_ ,?_⟩
  · intro n
    have H := (hτ.min (hb n)).min_const T
    exact (show (fun w => (s n w : WithTop ℝ≥0)) = r n from funext (he n)).symm ▸ H
  · intro n w
    refine ⟨ENNReal.coe_le_coe.mp (by rw [he]; exact hrT n w),
        by rw [he]; exact (min_le_left _ _).trans (min_le_left _ _),?_⟩
    intro h
    change s n w = 0 at h
    have H := he n w
    rw [h,ENNReal.coe_zero] at H
    have hT' : (T:ℝ≥0∞) ≠ 0 := by exact_mod_cast hT.ne'
    have hT1 : min (min (τ w) (b n w)) (T:ℝ≥0∞) = 0 := H.symm
    have hm : min (τ w) (b n w) = 0 := by
      rcases le_total (min (τ w) (b n w)) (T:ℝ≥0∞) with hle | hle
      · simpa only [min_eq_left hle] using hT1
      · exact (hT' (by simpa only [min_eq_right hle] using hT1)).elim
    rcases le_total (τ w) (b n w) with hle | hle
    · simpa only [min_eq_left hle] using hm
    · exact (hB0 n w (by simpa only [min_eq_right hle] using hm)).elim
  · intro n w t ht
    have H : (t:ℝ≥0∞) < b n w :=
      (ENNReal.coe_lt_coe.mpr ht).trans_le (by rw [he]; exact (min_le_left _ _).trans (min_le_right _ _))
    have hY : X.X t w ≤ (n:ℝ)+1 := by
      by_contra hh
      exact H.not_ge (iInf_le_of_le t (iInf_le_of_le (not_le.mp hh) le_rfl))
    linarith
  · intro w
    obtain ⟨n,hn⟩ := exists_nat_ge (runningSup X T w)
    filter_upwards [eventually_ge_atTop n] with k hk
    have hUpper : (T:ℝ≥0∞) ≤ b k w := by
      apply le_iInf; intro t
      apply le_iInf; intro hHit
      apply ENNReal.coe_le_coe.mpr
      by_contra ht
      have hB := runningSup_monotone_and_path_le X w
      have hX := (hB.2 t).trans (hB.1 (not_le.mp ht).le)
      have hk' : (n:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    change (min (min (τ w) (b k w)) (T:ℝ≥0∞)).toNNReal = _
    rw [min_assoc,min_eq_right hUpper]
