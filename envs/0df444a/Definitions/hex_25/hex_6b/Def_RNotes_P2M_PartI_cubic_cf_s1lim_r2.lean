-- Prove2me | Definitions.hex_25.hex_6b.Def_RNotes_P2M_PartI_cubic_cf_s1lim_r2
-- name    : RNotes_P2M_PartI_cubic_cf_s1lim_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:29:21.735781+00:00
-- url     : https://prove2.me/theorems/256b2656-8a38-56c9-a855-2f3a63ed01b6
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_s1lim
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_s1lim` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_s1lim of the rnote repository at 702b352d.

import Definitions.hex_4c.hex_7a.Def_RNotes_P2M_PartI_cubic_cf_s1_r2
import Definitions.hex_2e.hex_da.Def_RNotes_P2M_PartI_cubic_cf_limit_r2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 1000000

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

noncomputable section

/-- `‖(a;Q)_n‖ ≤ 2^n` when `‖a‖ ≤ 1` and `‖Q‖ ≤ 1`. -/
lemma s1lim_norm_qPoch_le_two_pow (a Q : ℂ) (ha : ‖a‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (n : ℕ) :
    ‖RNotesQseries.qPoch a Q n‖ ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RNotesQseries.qPoch_succ, norm_mul, pow_succ]
    have h1 : ‖1 - a * Q^n‖ ≤ 2 := by
      have h := norm_sub_le (1:ℂ) (a * Q^n)
      rw [norm_one, norm_mul, norm_pow] at h
      have hp : ‖Q‖^n ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ
      have hm : ‖a‖ * ‖Q‖^n ≤ 1 * 1 :=
        mul_le_mul ha hp (pow_nonneg (norm_nonneg Q) n) zero_le_one
      linarith
    exact mul_le_mul ih h1 (norm_nonneg _) (by positivity)

/-- Tannery for `∑_{n ≤ N} T N n`. -/
lemma s1lim_tendsto_range_sum (T : ℕ → ℕ → ℂ) (g : ℕ → ℂ) (bound : ℕ → ℝ)
    (hb : Summable bound)
    (hT : ∀ n, Tendsto (fun N => T N n) atTop (𝓝 (g n)))
    (hbd : ∀ N n, n ≤ N → ‖T N n‖ ≤ bound n) :
    Tendsto (fun N => ∑ n ∈ Finset.range (N+1), T N n) atTop (𝓝 (∑' n, g n)) := by
  have hsum : (fun N => ∑ n ∈ Finset.range (N+1), T N n) =
      fun N => ∑' n, (if n ≤ N then T N n else 0) := by
    funext N
    have h0 : ∀ n ∉ Finset.range (N+1), (if n ≤ N then T N n else 0) = 0 := by
      intro n hn
      have : ¬ n ≤ N := fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      rw [if_neg this]
    rw [tsum_eq_sum h0]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
  rw [hsum]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun N n => if n ≤ N then T N n else 0) hb (fun n => ?_)
    (Eventually.of_forall fun N n => ?_)
  · refine (hT n).congr' ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    simp only [if_pos hN]
  · by_cases h : n ≤ N
    · simp only [if_pos h]; exact hbd N n h
    · simp only [if_neg h, norm_zero]; exact (norm_nonneg _).trans (hbd n n le_rfl)

/-- A uniform positive lower bound for `‖(Q;Q)_m‖` when `‖Q‖ < 1`. -/
lemma exists_qPochhammer_norm_lower (Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c ≤ ‖RNotesQseries.qPochhammer Q m‖ := by
  obtain ⟨c, hc0, hc⟩ := exists_finiteQPoch_norm_lower Q Q hQ (qPoch_inf_ne_zero Q hQ).1
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hc
  have hfac : ∀ k : ℕ, 0 < 1 - ‖Q‖^(k+1) := fun k => by
    have h := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero k)
    exact sub_pos.mpr h
  have hanti : Antitone (fun n : ℕ => ∏ k ∈ Finset.range n, (1 - ‖Q‖^(k+1))) := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    show ∏ k ∈ Finset.range (n+1), (1 - ‖Q‖^(k+1)) ≤ ∏ k ∈ Finset.range n, (1 - ‖Q‖^(k+1))
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun k _ => (hfac k).le)
      (by have := pow_nonneg (norm_nonneg Q) (n+1); linarith)
  refine ⟨min c (∏ k ∈ Finset.range M, (1 - ‖Q‖^(k+1))),
    lt_min hc0 (Finset.prod_pos fun k _ => hfac k), fun m => ?_⟩
  by_cases h : M ≤ m
  · have hm : c ≤ ‖RNotesQseries.qPochhammer Q m‖ := by
      simpa only [RNotes.Upstream.finiteQPoch, RNotesQseries.qPoch_q_eq_qPochhammer]
        using hM m h
    exact (min_le_left _ _).trans hm
  · have hm' : m ≤ M := by omega
    exact (min_le_right _ _).trans ((hanti hm').trans (norm_qPochhammer_ge Q hQ m))

/-- Summability of the Gaussian majorant `c^n * ρ^(a n^2 + b n)`. -/
lemma summable_exp_gauss (ρ c : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : 0 ≤ c)
    (a b : ℕ) (ha : 0 < a) :
    Summable (fun n : ℕ => c^n * ρ^(a*n*n + b*n)) := by
  have ht : Tendsto (fun n : ℕ => c * ρ^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul c
  have hev : ∀ᶠ n in atTop, c * ρ^n ≤ 1/2 := ht.eventually_le_const (by norm_num)
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  filter_upwards [hev] with n hn
  show ‖c^(n+1) * ρ^(a*(n+1)*(n+1) + b*(n+1))‖ ≤ 1/2 * ‖c^n * ρ^(a*n*n + b*n)‖
  have hexp : a*(n+1)*(n+1) + b*(n+1) = (a*n*n + b*n) + (a*(2*n+1)+b) := by ring
  have hle : ρ^(a*(2*n+1)+b) ≤ ρ^n := pow_le_pow_of_le_one hρ0 hρ1.le
    (by have := Nat.le_mul_of_pos_left (2*n+1) ha; omega)
  have hX : 0 ≤ c^n * ρ^(a*n*n + b*n) := by positivity
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ c^(n+1) * ρ^(a*(n+1)*(n+1) + b*(n+1))),
    Real.norm_of_nonneg hX, hexp, pow_add ρ (a*n*n+b*n) (a*(2*n+1)+b), pow_succ c n]
  calc c^n * c * (ρ^(a*n*n+b*n) * ρ^(a*(2*n+1)+b))
      = (c * ρ^(a*(2*n+1)+b)) * (c^n * ρ^(a*n*n + b*n)) := by ring
    _ ≤ (c * ρ^n) * (c^n * ρ^(a*n*n + b*n)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hc) hX
    _ ≤ 1/2 * (c^n * ρ^(a*n*n + b*n)) := mul_le_mul_of_nonneg_right hn hX

/-- The LHS of the finite `S_1` identity tends to `S_1(q) / (q^2;q^2)_∞`. -/
lemma S1_lhs_limit (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N+1),
      RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n) /
        (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^4) (q^4) n))
      atTop (𝓝 (S1 q / RNotes.qPochhammerInfinity (q^2) (q^2))) := by
  have hQ : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hQ4 : ‖q^4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨c2, hc2, hc2b⟩ := exists_qPochhammer_norm_lower (q^2) hQ
  obtain ⟨c4, hc4, hc4b⟩ := exists_qPochhammer_norm_lower (q^4) hQ4
  have hP : RNotes.qPochhammerInfinity (q^2) (q^2) ≠ 0 := (qPoch_inf_ne_zero (q^2) hQ).1
  have hE : Tendsto (fun M : ℕ => RNotesQseries.qPochhammer (q^2) M) atTop
      (𝓝 (RNotes.qPochhammerInfinity (q^2) (q^2))) := by
    convert RNotes.tendsto_finiteQPoch_atTop (q^2) (q^2) hQ using 1
    ext M
    exact (RNotesQseries.qPoch_q_eq_qPochhammer (q^2) M).symm
  have hs : Summable (fun n : ℕ => (2:ℝ)^n * ‖q‖^(1*n*n + 2*n)) :=
    summable_exp_gauss ‖q‖ 2 (norm_nonneg q) hq1 (by norm_num) 1 2 one_pos
  simp only [one_mul] at hs
  have key : S1 q / RNotes.qPochhammerInfinity (q^2) (q^2) =
      ∑' n : ℕ, RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n) /
        (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotesQseries.qPoch (q^4) (q^4) n) := by
    rw [S1, ← tsum_div_const]
    refine tsum_congr (fun n => ?_); ring
  rw [key]
  refine s1lim_tendsto_range_sum
    (fun N n => RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n) /
      (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^4) (q^4) n))
    (fun n => RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n) /
      (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotesQseries.qPoch (q^4) (q^4) n))
    (fun n => (2:ℝ)^n * ‖q‖^(n*n+2*n) / (c2*c4)) (hs.div_const _) (fun n => ?_) (fun N n _ => ?_)
  · have hB : RNotesQseries.qPoch (q^4) (q^4) n ≠ 0 := by
      rw [RNotesQseries.qPoch_q_eq_qPochhammer]
      exact qPochhammer_ne_zero_of_norm_lt_one (q^4) hQ4 n
    have h1 : Tendsto (fun N : ℕ => RNotesQseries.qPochhammer (q^2) (N-n)) atTop
        (𝓝 (RNotes.qPochhammerInfinity (q^2) (q^2))) :=
      hE.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b+n, fun N hN => by omega⟩)
    exact tendsto_const_nhds.div (h1.mul_const _) (mul_ne_zero hP hB)
  · beta_reduce
    have hA : ‖RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n)‖ ≤ 2^n * ‖q‖^(n*n+2*n) := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (s1lim_norm_qPoch_le_two_pow (-q) (q^2)
        (by rw [norm_neg]; exact hq1.le) hQ.le n) (by positivity)
    have hden : c2 * c4 ≤ ‖RNotesQseries.qPochhammer (q^2) (N-n) *
        RNotesQseries.qPoch (q^4) (q^4) n‖ := by
      rw [norm_mul, RNotesQseries.qPoch_q_eq_qPochhammer]
      exact mul_le_mul (hc2b _) (hc4b _) hc4.le (norm_nonneg _)
    rw [norm_div]
    calc _ ≤ ‖RNotesQseries.qPoch (-q) (q^2) n * q^(n*n+2*n)‖ / (c2*c4) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hc2 hc4) hden
      _ ≤ _ := div_le_div_of_nonneg_right hA (mul_pos hc2 hc4).le

/-- The RHS of the finite `S_1` identity tends to the claimed expression. -/
lemma S1_rhs_limit (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => (1+q) * RNotesQseries.qPoch (-q^3) (q^2) N *
      (∑ n ∈ Finset.range (N+1), (-1)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1)) /
        (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^2) (q^2) (N+n+1))))
      atTop (𝓝 ((1+q) * RNotes.qPochhammerInfinity (-(q^3)) (q^2) *
        ((∑' n : ℕ, (-1)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1))) /
        (RNotes.qPochhammerInfinity (q^2) (q^2))^2))) := by
  have hQ : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨c2, hc2, hc2b⟩ := exists_qPochhammer_norm_lower (q^2) hQ
  have hP : RNotes.qPochhammerInfinity (q^2) (q^2) ≠ 0 := (qPoch_inf_ne_zero (q^2) hQ).1
  have hEp : Tendsto (fun M : ℕ => RNotesQseries.qPoch (q^2) (q^2) M) atTop
      (𝓝 (RNotes.qPochhammerInfinity (q^2) (q^2))) :=
    RNotes.tendsto_finiteQPoch_atTop (q^2) (q^2) hQ
  have hE : Tendsto (fun M : ℕ => RNotesQseries.qPochhammer (q^2) M) atTop
      (𝓝 (RNotes.qPochhammerInfinity (q^2) (q^2))) := by
    convert RNotes.tendsto_finiteQPoch_atTop (q^2) (q^2) hQ using 1
    ext M
    exact (RNotesQseries.qPoch_q_eq_qPochhammer (q^2) M).symm
  have h3 : Tendsto (fun N : ℕ => RNotesQseries.qPoch (-q^3) (q^2) N) atTop
      (𝓝 (RNotes.qPochhammerInfinity (-(q^3)) (q^2))) :=
    RNotes.tendsto_finiteQPoch_atTop (-(q^3)) (q^2) hQ
  have hs : Summable (fun n : ℕ => (1:ℝ)^n * ‖q‖^(3*n*n + 2*n)) :=
    summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 2 (by norm_num)
  simp only [one_pow, one_mul] at hs
  have hsum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N+1),
      (-1)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1)) /
        (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^2) (q^2) (N+n+1)))
      atTop (𝓝 (∑' n : ℕ, (-1)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1)) /
        (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2)))) := by
    refine s1lim_tendsto_range_sum
      (fun N n => (-1)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1)) /
        (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^2) (q^2) (N+n+1)))
      (fun n => (-1)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1)) /
        (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2)))
      (fun n => 2 * ‖q‖^(3*n*n+2*n) / (c2*c2)) ((hs.mul_left 2).div_const _) (fun n => ?_) (fun N n _ => ?_)
    · have hsub : Tendsto (fun N : ℕ => N - n) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b+n, fun N hN => by omega⟩
      have hadd : Tendsto (fun N : ℕ => N + n + 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
      have h1 : Tendsto (fun N : ℕ => RNotesQseries.qPochhammer (q^2) (N-n)) atTop
          (𝓝 (RNotes.qPochhammerInfinity (q^2) (q^2))) := hE.comp hsub
      have h2 : Tendsto (fun N : ℕ => RNotesQseries.qPoch (q^2) (q^2) (N+n+1)) atTop
          (𝓝 (RNotes.qPochhammerInfinity (q^2) (q^2))) := hEp.comp hadd
      exact tendsto_const_nhds.div (h1.mul h2) (mul_ne_zero hP hP)
    · beta_reduce
      have hx : 0 ≤ ‖q‖^(3*n*n+2*n) := pow_nonneg (norm_nonneg q) _
      have hone : ‖(1:ℂ) - q^(2*n+1)‖ ≤ 2 := by
        have h := norm_sub_le (1:ℂ) (q^(2*n+1))
        rw [norm_one, norm_pow] at h
        have h' : ‖q‖^(2*n+1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
        linarith
      have hA : ‖(-1:ℂ)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1))‖ ≤ 2 * ‖q‖^(3*n*n+2*n) := by
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have := mul_le_mul_of_nonneg_left hone hx; linarith
      have hden : c2 * c2 ≤ ‖RNotesQseries.qPochhammer (q^2) (N-n) *
          RNotesQseries.qPoch (q^2) (q^2) (N+n+1)‖ := by
        rw [norm_mul, RNotesQseries.qPoch_q_eq_qPochhammer]
        exact mul_le_mul (hc2b _) (hc2b _) hc2.le (norm_nonneg _)
      rw [norm_div]
      calc _ ≤ ‖(-1:ℂ)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1))‖ / (c2*c2) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hc2 hc2) hden
        _ ≤ _ := div_le_div_of_nonneg_right hA (mul_pos hc2 hc2).le
  rw [tsum_div_const, ← sq (RNotes.qPochhammerInfinity (q^2) (q^2))] at hsum
  exact ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1+q : ℂ)) atTop (𝓝 (1+q))).mul h3).mul hsum

/-- Lemma 45: the unilateral limit of the finite `S_1` identity. -/
theorem S1_limit_unilateral (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    S1 q = (1+q) * RNotes.qPochhammerInfinity (-(q^3)) (q^2) /
      RNotes.qPochhammerInfinity (q^2) (q^2) *
      ∑' n : ℕ, (-1)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1)) := by
  have hQ : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hP : RNotes.qPochhammerInfinity (q^2) (q^2) ≠ 0 := (qPoch_inf_ne_zero (q^2) hQ).1
  have hL := Filter.Tendsto.congr (fun N => finite_S1_identity q N hq hq1) (S1_lhs_limit q hq hq1)
  have hu := tendsto_nhds_unique hL (S1_rhs_limit q hq hq1)
  rw [div_eq_iff hP] at hu
  rw [hu]
  field_simp
  try ring

end
end RamanujanLostNotebook.PartI


