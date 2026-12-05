-- Prove2me | solution 1 for ErlangA.Abandonment.abandonment_balance
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:18:49.393054+00:00
-- url     : https://prove2.me/submissions/d5a45120-db6b-49de-924f-c8497c1428ed

import Mathlib
import Definitions.hex_7c.hex_86.Def_ErlangA_Abandonment_Model
open Filter Topology

open Filter Topology ErlangA.Abandonment

private lemma dep_pos {N : ℕ} (hN : 1 ≤ N) {μ θ : ℝ} (hm : 0 < μ) (ht : 0 < θ) (k : ℕ) :
    0 < deathRate N μ θ (k+1) := by
  have h : 0 < min (k+1) N := lt_min (by omega) (by omega)
  unfold deathRate
  positivity

private lemma wt_tail {N k : ℕ} {l μ θ : ℝ} (hk : N ≤ k) :
    weight N l μ θ k = (∏ j ∈ Finset.Icc (N+1) k, l / ((N : ℝ)*μ + ((j-N : ℕ) : ℝ)*θ)) *
      ((l/μ)^N / (N.factorial : ℝ)) := by
  rcases hk.eq_or_lt with h | h
  · subst k
    simp [weight, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self N)]
  · simp [weight, not_le.mpr h]

private lemma wt_step {N : ℕ} {l μ θ : ℝ} (hm : 0 < μ) (k : ℕ) :
    weight N l μ θ (k+1) = (l / deathRate N μ θ (k+1)) * weight N l μ θ k := by
  by_cases hk : k+1 ≤ N
  · have hk' : k ≤ N := by omega
    simp only [weight, if_pos hk, if_pos hk', deathRate, min_eq_left hk,
      Nat.sub_eq_zero_of_le hk, Nat.cast_zero, zero_mul, add_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm.ne', hf, hkpos] <;> ring
  · have h : N ≤ k := by omega
    rw [wt_tail (by omega : N ≤ k+1), wt_tail h, Finset.prod_Icc_succ_top (by omega : N+1 ≤ k+1)]
    simp only [deathRate, min_eq_right (by omega : N ≤ k+1)]
    ring

private lemma wt_pos {N : ℕ} (hN : 1 ≤ N) {l μ θ : ℝ}
    (hl : 0 < l) (hm : 0 < μ) (ht : 0 < θ) (k : ℕ) : 0 < weight N l μ θ k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [wt_step hm k]
    exact mul_pos (div_pos hl (dep_pos hN hm ht k)) ih

private lemma wt_sum {N : ℕ} (hN : 1 ≤ N) {l μ θ : ℝ} (hl : 0 < l) (hm : 0 < μ) (ht : 0 < θ) :
    Summable (weight N l μ θ) := by
  obtain ⟨m, hm'⟩ := exists_nat_gt (2*l/θ)
  apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
  apply eventually_atTop.2
  refine ⟨N+m, ?_⟩
  intro k hk
  have hcast : (m : ℝ) ≤ ((k+1-N : ℕ) : ℝ) := by exact_mod_cast (show m ≤ k+1-N by omega)
  have hbound : 2*l ≤ deathRate N μ θ (k+1) := by
    have hmθ := (div_lt_iff₀ ht).mp hm'
    unfold deathRate
    nlinarith [mul_nonneg (Nat.cast_nonneg (min (k+1) N) : (0:ℝ) ≤ _) hm.le,
      mul_le_mul_of_nonneg_right hcast ht.le]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (wt_pos hN hl hm ht (k+1)),
    abs_of_pos (wt_pos hN hl hm ht k), wt_step hm k]
  apply mul_le_mul_of_nonneg_right _ (wt_pos hN hl hm ht k).le
  apply (div_le_iff₀ (dep_pos hN hm ht k)).2
  linarith

theorem solution (N : ℕ) (hN : 1 ≤ N) (lam μ θ : ℝ)
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) :
    HasSum (fun k : ℕ => θ * (((k - N : ℕ) : ℝ) * stationaryDist N lam μ θ k))
      (lam * probAbandon N lam μ θ) := by
  let π := stationaryDist N lam μ θ
  let w := weight N lam μ θ
  let Z := ∑' k, w k
  have hw : Summable w := wt_sum hN hlam hμ hθ
  have hwpos (k : ℕ) : 0 < w k := wt_pos hN hlam hμ hθ k
  have hZ : 0 < Z := hw.tsum_pos (fun k => (hwpos k).le) 0 (hwpos 0)
  have hπ (k : ℕ) : 0 ≤ π k := (div_pos (hwpos k) hZ).le
  have hπsum : Summable π := (hw.hasSum.div_const Z).summable
  let a (n : ℕ) := ((n : ℝ)+1)*θ
  let D (n : ℕ) := (N : ℝ)*μ + a n
  let term (n : ℕ) := π (N+n) * (a n / D n)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hD (n : ℕ) : 0 < D n := add_pos_of_nonneg_of_pos (by positivity) (ha n)
  have htail : Summable (fun n => π (N+n)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff (f := π) N).2 hπsum
  have ht : Summable term := by
    apply Summable.of_nonneg_of_le _ _ htail
    · intro n
      exact mul_nonneg (hπ _) (div_nonneg (ha n).le (hD n).le)
    · intro n
      apply mul_le_of_le_one_right (hπ _)
      apply (div_le_one (hD n)).2
      dsimp [D]
      linarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ _) hμ.le]
  let f (k : ℕ) := θ * (((k-N : ℕ) : ℝ) * π k)
  have equal (n : ℕ) : f (n+(N+1)) = lam * term n := by
    have hr : deathRate N μ θ (N+n+1) = D n := by
      have hsub : N+n+1-N = n+1 := by omega
      simp [deathRate, min_eq_right (by omega : N ≤ N+n+1), hsub, D, a]
    have step : π (N+n+1) = (lam / D n) * π (N+n) := by
      change weight N lam μ θ (N+n+1) / Z = lam / D n * (weight N lam μ θ (N+n) / Z)
      rw [wt_step hμ (N+n), hr]
      ring
    dsimp only [f, term]
    rw [show n+(N+1) = N+n+1 by omega, show N+n+1-N = n+1 by omega, step, Nat.cast_succ]
    dsimp only [a]
    ring
  have hs : HasSum (fun n => f (n+(N+1))) (lam * probAbandon N lam μ θ) := by
    change HasSum (fun n => f (n+(N+1))) (lam * ∑' n, term n)
    simpa only [equal] using ht.hasSum.mul_left lam
  have hzero : ∑ i ∈ Finset.range (N+1), f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [f, Nat.sub_eq_zero_of_le (by omega : i ≤ N)]
  simpa only [hzero, add_zero] using (hasSum_nat_add_iff (f := f) (N+1)).mp hs
