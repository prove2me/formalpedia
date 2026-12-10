-- Prove2me | solution 1 for Mata2024.Bridges.regulatedLeftGrid
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:23:14.482097+00:00
-- url     : https://prove2.me/submissions/6024521e-4d93-4ad9-a19f-721e2bd05e22

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution (T : ℝ) (hT : 0 ≤ T) (F G : ℝ → ℝ)
    (hI : IntervalIntegrable F volume 0 T)
    (hG : MonotoneOn G (Icc 0 T))
    (hMod : ∀ η > 0, ∃ d > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      s ≤ t → t-s ≤ d → |F t-F s| ≤ η + (G t-G s)) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    Tendsto (fun n => ∑ k ∈ Finset.range (n+1), δ n*F ((k:ℝ)*δ n))
      atTop (𝓝 (∫ t in (0:ℝ)..T,F t)) := by
  let δ (n : ℕ) := T/((n:ℝ)+1)
  let a (n k : ℕ) := (k:ℝ)*δ n
  have hδ0 (n : ℕ) : 0 ≤ δ n := div_nonneg hT (by positivity)
  have ha0 (n : ℕ) : a n 0 = 0 := by simp [a]
  have haT (n : ℕ) : a n (n+1) = T := by
    dsimp [a,δ]
    push_cast
    field_simp
  have hΔ (n k : ℕ) : a n (k+1)-a n k = δ n := by simp [a,add_mul]
  have hMon (n : ℕ) : Monotone (a n) := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hxy) (hδ0 n)
  have haR (n k : ℕ) (hk : k ≤ n+1) : a n k ∈ Icc 0 T := by
    refine ⟨?_,?_⟩
    · simpa only [ha0] using hMon n (show 0 ≤ k from Nat.zero_le _)
    · simpa only [haT] using hMon n hk
  have hi (n k : ℕ) (hk : k < n+1) : IntervalIntegrable F volume (a n k) (a n (k+1)) :=
    hI.mono_set (by
      rw [uIcc_of_le hT,uIcc_of_le (hMon n (Nat.le_succ k))]
      exact Icc_subset_Icc (haR n k hk.le).1 (haR n (k+1) hk).2)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,mul_zero,div_eq_mul_inv,one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(2*(1+T))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨d,hd,hmod⟩ := hMod η hη
  have hδ' : Tendsto (fun n => δ n*(G T-G 0)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hδ.mul_const (G T-G 0)
  filter_upwards [hδ.eventually (Iio_mem_nhds hd),hδ'.eventually (Iio_mem_nhds (half_pos hε))] with n hn hn'
  have step (k : ℕ) (hk : k < n+1) :
      |δ n*F (a n k) - ∫ t in a n k..a n (k+1),F t|
      ≤ (η + (G (a n (k+1))-G (a n k)))*δ n := by
    let l := a n k
    let u := a n (k+1)
    have hle : l ≤ u := hMon n (Nat.le_succ _)
    have he : δ n*F l = ∫ _ in l..u,F l := by
      rw [intervalIntegral.integral_const,smul_eq_mul,hΔ n k]
    rw [he,← intervalIntegral.integral_sub intervalIntegrable_const (hi n k hk),← Real.norm_eq_abs]
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := l) (b := u) (f := fun t => F l-F t)
      (C := η+(G u-G l)) (fun t ht => by
        rw [Real.norm_eq_abs,abs_sub_comm]
        rw [uIoc_of_le hle] at ht
        have hTa : t ∈ Icc 0 T :=
          ⟨(haR n k hk.le).1.trans ht.1.le,ht.2.trans (haR n (k+1) hk).2⟩
        have H := hmod l (haR n k hk.le) t hTa ht.1.le
          (by have hg : u-l = δ n := hΔ n k; linarith [ht.2,hn.le])
        exact H.trans (by have H := hG hTa (haR n (k+1) hk) ht.2; linarith))
    rw [show u-l = δ n from hΔ n k,abs_of_nonneg (hδ0 n)] at H
    exact H
  have hEq : (∑ k ∈ Finset.range (n+1), ∫ t in a n k..a n (k+1), F t) = ∫ t in (0:ℝ)..T,F t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k hk => hi n k hk),ha0,haT]
  have hTel (m : ℕ) :
      (∑ k ∈ Finset.range m, (G (a n (k+1))-G (a n k))) = G (a n m)-G (a n 0) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; ring
  have hB : |(∑ k ∈ Finset.range (n+1), δ n*F (a n k)) - ∫ t in (0:ℝ)..T,F t|
      ≤ η*T+δ n*(G T-G 0) := by
    rw [← hEq,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ Finset.range (n+1), |δ n*F (a n k) - ∫ t in a n k..a n (k+1),F t| := by
        simpa [Real.norm_eq_abs] using norm_sum_le (Finset.range (n+1)) (fun k =>
          δ n*F (a n k) - ∫ t in a n k..a n (k+1),F t)
      _ ≤ ∑ k ∈ Finset.range (n+1),(η+(G (a n (k+1))-G (a n k)))*δ n :=
        Finset.sum_le_sum (fun k hk => step k (Finset.mem_range.mp hk))
      _ = _ := by
        rw [← Finset.sum_mul]
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,hTel,ha0,haT]
        have e : ((n+1:ℕ):ℝ)*δ n = T := haT n
        calc
          _ = η*(((n+1:ℕ):ℝ)*δ n)+δ n*(G T-G 0) := by ring
          _ = _ := by rw [e]
  change dist (∑ k ∈ Finset.range (n+1), δ n*F (a n k)) (∫ t in (0:ℝ)..T,F t) < ε
  rw [Real.dist_eq]
  refine hB.trans_lt ?_
  have hηT : η*T ≤ ε/2 := by
    dsimp [η]
    have H : (ε/(2*(1+T)))*(1+T) = ε/2 := by field_simp <;> ring
    nlinarith [mul_nonneg hη.le hT]
  linarith
