-- Prove2me | Definitions.hex_a1.hex_bc.Def_RNotes_P2M_PartI_cubic_cf_s0lim_r2
-- name    : RNotes_P2M_PartI_cubic_cf_s0lim_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:30:50.459152+00:00
-- url     : https://prove2.me/theorems/a1bc1a7c-dfc6-5df3-97d5-53986c04a461
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_s0lim
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_s0lim` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_s0lim of the rnote repository at 702b352d.

import Definitions.hex_34.hex_9d.Def_RNotes_P2M_PartI_cubic_cf_s0_r2
import Definitions.hex_25.hex_6b.Def_RNotes_P2M_PartI_cubic_cf_s1lim_r2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 2000000

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

noncomputable section

/-- The bilateral sum `∑_{n∈Z} (-1)^n q^{3n^2}` equals `1 + 2∑_{n≥1} (-1)^n q^{3n^2}`. -/
lemma tsum_neg_one_qpow_three_sq (q : ℂ) (hq1 : ‖q‖ < 1) :
    (∑' n : ℤ, (-1:ℂ)^n * q^(3*n*n)) =
      1 + 2 * ∑' n : ℕ, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) := by
  let f : ℤ → ℂ := fun n => (-1:ℂ)^n * q^(3*n*n)
  have hf_nat : ∀ n : ℕ, f (n+1) = (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) := by
    intro n
    simp only [f]
    have hcast : 3*((n:ℤ)+1)*((n:ℤ)+1) = ((3*(n+1)*(n+1) : ℕ) : ℤ) := by push_cast; ring
    have hcast2 : ((n:ℤ)+1) = ((n+1:ℕ):ℤ) := by push_cast; ring
    rw [hcast, hcast2, zpow_natCast, zpow_natCast]
  have hf_neg : ∀ n : ℕ, f (-(n+1)) = (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) := by
    intro n
    simp only [f]
    have hcast : 3 * -(((n+1:ℕ):ℤ)) * -(((n+1:ℕ):ℤ)) = ((3*(n+1)*(n+1) : ℕ) : ℤ) := by push_cast; ring
    have hcast2 : -((n:ℤ)+1) = -(((n+1:ℕ):ℤ)) := by push_cast; ring
    have hneg : (-1:ℂ) ^ (-(((n+1:ℕ):ℤ))) = (-1:ℂ)^(n+1) := by
      rw [zpow_neg, zpow_natCast]
      have hsq : ((-1:ℂ) ^ (n+1)) * ((-1:ℂ) ^ (n+1)) = 1 := by
        rw [← pow_add, show (n+1)+(n+1) = 2*(n+1) by ring, pow_mul]
        norm_num
      rw [inv_eq_of_mul_eq_one_right hsq]
    rw [hcast2, hneg, hcast, zpow_natCast]
  have hf_norm_nat : ∀ n : ℕ, ‖f (n+1)‖ = ‖q‖^(3*(n+1)*(n+1)) := by
    intro n
    rw [hf_nat n, norm_mul]
    simp [norm_pow]
  have hf_norm_neg : ∀ n : ℕ, ‖f (-(n+1))‖ = ‖q‖^(3*(n+1)*(n+1)) := by
    intro n
    rw [hf_neg n, norm_mul]
    simp [norm_pow]
  have hp : Summable (fun n : ℕ => f (n+1)) := by
    apply Summable.of_norm
    have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 6 (by norm_num)
    simp only [one_pow, one_mul] at h
    have h' : Summable (fun n : ℕ => ‖q‖^(3*(n+1)*(n+1))) :=
      (h.mul_left (‖q‖^3)).congr (fun n => by rw [← pow_add]; congr 1; ring)
    refine h'.congr (fun n => ?_)
    rw [hf_norm_nat n]
  have hn : Summable (fun n : ℕ => f (-(n+1))) := by
    apply Summable.of_norm
    have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 6 (by norm_num)
    simp only [one_pow, one_mul] at h
    have h' : Summable (fun n : ℕ => ‖q‖^(3*(n+1)*(n+1))) :=
      (h.mul_left (‖q‖^3)).congr (fun n => by rw [← pow_add]; congr 1; ring)
    refine h'.congr (fun n => ?_)
    rw [hf_norm_neg n]
  have hsplit := tsum_of_add_one_of_neg_add_one hp hn
  rw [hsplit]
  have hzero : f 0 = 1 := by simp [f]
  rw [hzero]
  have hcongr : (∑' n : ℕ, f (-(n+1))) = ∑' n : ℕ, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) :=
    tsum_congr hf_neg
  have hcongr2 : (∑' n : ℕ, f (n+1)) = ∑' n : ℕ, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) :=
    tsum_congr hf_nat
  rw [hcongr, hcongr2]
  ring

/-- The LHS of the finite `S_0` identity tends to `S_0(q) / (q^2;q^2)_∞`. -/
lemma S0_lhs_limit (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N+1),
      RNotesQseries.qPoch (-q) (q^2) n * q^(n*n) /
        (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^4) (q^4) n))
      atTop (𝓝 (S0 q / RNotes.qPochhammerInfinity (q^2) (q^2))) := by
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
  have hs : Summable (fun n : ℕ => (2:ℝ)^n * ‖q‖^(n*n)) := by
    have h := summable_exp_gauss ‖q‖ 2 (norm_nonneg q) hq1 (by norm_num) 1 0 (by norm_num)
    simpa using h
  have key : S0 q / RNotes.qPochhammerInfinity (q^2) (q^2) =
      ∑' n : ℕ, RNotesQseries.qPoch (-q) (q^2) n * q^(n*n) /
        (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotesQseries.qPoch (q^4) (q^4) n) := by
    rw [S0, ← tsum_div_const]
    refine tsum_congr (fun n => ?_); ring
  rw [key]
  refine s1lim_tendsto_range_sum
    (fun N n => RNotesQseries.qPoch (-q) (q^2) n * q^(n*n) /
      (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^4) (q^4) n))
    (fun n => RNotesQseries.qPoch (-q) (q^2) n * q^(n*n) /
      (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotesQseries.qPoch (q^4) (q^4) n))
    (fun n => (2:ℝ)^n * ‖q‖^(n*n) / (c2*c4)) (hs.div_const _) (fun n => ?_) (fun N n _ => ?_)
  · have hB : RNotesQseries.qPoch (q^4) (q^4) n ≠ 0 := by
      rw [RNotesQseries.qPoch_q_eq_qPochhammer]
      exact qPochhammer_ne_zero_of_norm_lt_one (q^4) hQ4 n
    have h1 : Tendsto (fun N : ℕ => RNotesQseries.qPochhammer (q^2) (N-n)) atTop
        (𝓝 (RNotes.qPochhammerInfinity (q^2) (q^2))) :=
      hE.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b+n, fun N hN => by omega⟩)
    exact tendsto_const_nhds.div (h1.mul_const _) (mul_ne_zero hP hB)
  · beta_reduce
    have hA : ‖RNotesQseries.qPoch (-q) (q^2) n * q^(n*n)‖ ≤ 2^n * ‖q‖^(n*n) := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (s1lim_norm_qPoch_le_two_pow (-q) (q^2)
        (by rw [norm_neg]; exact hq1.le) hQ.le n) (by positivity)
    have hden : c2 * c4 ≤ ‖RNotesQseries.qPochhammer (q^2) (N-n) *
        RNotesQseries.qPoch (q^4) (q^4) n‖ := by
      rw [norm_mul, RNotesQseries.qPoch_q_eq_qPochhammer]
      exact mul_le_mul (hc2b _) (hc4b _) hc4.le (norm_nonneg _)
    rw [norm_div]
    calc _ ≤ ‖RNotesQseries.qPoch (-q) (q^2) n * q^(n*n)‖ / (c2*c4) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hc2 hc4) hden
      _ ≤ _ := div_le_div_of_nonneg_right hA (mul_pos hc2 hc4).le

/-- The RHS of the finite `S_0` identity tends to the claimed expression. -/
lemma S0_rhs_limit (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => RNotesQseries.qPoch (-q) (q^2) N *
      (1 / (RNotesQseries.qPochhammer (q^2) N)^2 +
        2 * ∑ n ∈ Finset.range N, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
          (RNotesQseries.qPochhammer (q^2) (N-(n+1)) * RNotesQseries.qPoch (q^2) (q^2) (N+(n+1)))))
      atTop (𝓝 (RNotes.qPochhammerInfinity (-q) (q^2) /
        (RNotes.qPochhammerInfinity (q^2) (q^2))^2 *
        (∑' n : ℤ, (-1:ℂ)^n * q^(3*n*n)))) := by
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
  have hq3 : Tendsto (fun N : ℕ => RNotesQseries.qPoch (-q) (q^2) N) atTop
      (𝓝 (RNotes.qPochhammerInfinity (-q) (q^2))) :=
    RNotes.tendsto_finiteQPoch_atTop (-q) (q^2) hQ
  have hA : Tendsto (fun N : ℕ => RNotesQseries.qPoch (-q) (q^2) N *
      (1 / (RNotesQseries.qPochhammer (q^2) N)^2))
      atTop (𝓝 (RNotes.qPochhammerInfinity (-q) (q^2) /
        (RNotes.qPochhammerInfinity (q^2) (q^2))^2)) := by
    have h2 : Tendsto (fun N : ℕ => RNotesQseries.qPochhammer (q^2) N) atTop
        (𝓝 (RNotes.qPochhammerInfinity (q^2) (q^2))) := hE
    have h3 : Tendsto (fun N : ℕ => (RNotesQseries.qPochhammer (q^2) N)^2) atTop
        (𝓝 ((RNotes.qPochhammerInfinity (q^2) (q^2))^2)) := h2.pow 2
    have h4' : Tendsto (fun N : ℕ => 1 / (RNotesQseries.qPochhammer (q^2) N)^2) atTop
        (𝓝 (1 / (RNotes.qPochhammerInfinity (q^2) (q^2))^2)) :=
      tendsto_const_nhds.div h3 (pow_ne_zero 2 hP)
    have h5 := hq3.mul h4'
    rwa [mul_one_div] at h5
  let T : ℕ → ℕ → ℂ := fun N n => if n = 0 then 0 else (-1:ℂ)^n * q^(3*n*n) /
    (RNotesQseries.qPochhammer (q^2) (N-n) * RNotesQseries.qPoch (q^2) (q^2) (N+n))
  have hT : (fun N : ℕ => ∑ n ∈ Finset.range N, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
      (RNotesQseries.qPochhammer (q^2) (N-(n+1)) * RNotesQseries.qPoch (q^2) (q^2) (N+(n+1))))
      = fun N : ℕ => ∑ n ∈ Finset.range (N+1), T N n := by
    funext N
    rw [Finset.sum_range_succ']
    simp [T]
  have hsumB : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
      (RNotesQseries.qPochhammer (q^2) (N-(n+1)) * RNotesQseries.qPoch (q^2) (q^2) (N+(n+1))))
      atTop (𝓝 (∑' n : ℕ, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
        (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2)))) := by
    rw [hT]
    have hs : Summable (fun n : ℕ => (1:ℝ)^n * ‖q‖^(3*n*n)) := by
      have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 0 (by norm_num)
      simpa using h
    have hbound : Summable (fun n : ℕ => 2 * ‖q‖^(3*n*n) / (c2*c2)) := by
      have h := (hs.mul_left 2).div_const (c2*c2)
      simpa using h
    have hsumB' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N+1), T N n) atTop
        (𝓝 (∑' n : ℕ, if n = 0 then 0 else (-1:ℂ)^n * q^(3*n*n) /
          (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2)))) := by
      refine s1lim_tendsto_range_sum T
        (fun n => if n = 0 then 0 else (-1:ℂ)^n * q^(3*n*n) /
          (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2)))
        (fun n => 2 * ‖q‖^(3*n*n) / (c2*c2)) hbound (fun n => ?_) (fun N n _ => ?_)
      · by_cases hn : n = 0
        · subst hn; simp [T]
        · simp only [T, if_neg hn]
          have hsub : Tendsto (fun N : ℕ => N - n) atTop atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b => ⟨b+n, fun N hN => by omega⟩
          have hadd : Tendsto (fun N : ℕ => N + n) atTop atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
          have h1 : Tendsto (fun N : ℕ => RNotesQseries.qPochhammer (q^2) (N-n)) atTop
              (𝓝 (RNotes.qPochhammerInfinity (q^2) (q^2))) := hE.comp hsub
          have h2 : Tendsto (fun N : ℕ => RNotesQseries.qPoch (q^2) (q^2) (N+n)) atTop
              (𝓝 (RNotes.qPochhammerInfinity (q^2) (q^2))) := hEp.comp hadd
          exact tendsto_const_nhds.div (h1.mul h2) (mul_ne_zero hP hP)
      · by_cases h0 : n = 0
        · subst h0; simp [T]; positivity
        · simp only [T, if_neg h0]
          have hA' : ‖(-1:ℂ)^n * q^(3*n*n)‖ = ‖q‖^(3*n*n) := by simp [norm_pow]
          have hden : c2 * c2 ≤ ‖RNotesQseries.qPochhammer (q^2) (N-n) *
              RNotesQseries.qPoch (q^2) (q^2) (N+n)‖ := by
            rw [norm_mul, RNotesQseries.qPoch_q_eq_qPochhammer]
            exact mul_le_mul (hc2b _) (hc2b _) hc2.le (norm_nonneg _)
          rw [norm_div, hA']
          calc ‖q‖^(3*n*n) / _ ≤ ‖q‖^(3*n*n) / (c2*c2) :=
                div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _) (mul_pos hc2 hc2) hden
            _ ≤ 2 * ‖q‖^(3*n*n) / (c2*c2) :=
                div_le_div_of_nonneg_right
                  (by linarith [pow_nonneg (norm_nonneg q) (3*n*n)]) (mul_pos hc2 hc2).le
    have hsum_g : Summable (fun n : ℕ => (-1:ℂ)^n * q^(3*n*n) /
        (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2))) := by
      refine Summable.div_const ?_ _
      refine Summable.of_norm ?_
      refine hs.congr (fun n => ?_)
      simp [norm_pow]
    have hs1 : Summable (fun n : ℕ =>
        (fun m : ℕ => if m = 0 then (0:ℂ) else (-1:ℂ)^m * q^(3*m*m) /
          (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2))) (n+1)) := by
      refine ((summable_nat_add_iff 1).mpr hsum_g).congr (fun n => ?_)
      simp
    have heq : (∑' n : ℕ, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
          (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2))) =
        ∑' n : ℕ, (if n = 0 then (0:ℂ) else (-1:ℂ)^n * q^(3*n*n) /
          (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2))) := by
      rw [tsum_eq_zero_add' (f := fun n : ℕ => if n = 0 then (0:ℂ) else (-1:ℂ)^n * q^(3*n*n) /
        (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2))) hs1,
        if_pos (rfl : (0:ℕ) = 0), zero_add]
      exact tsum_congr (fun n => (if_neg (Nat.succ_ne_zero n)).symm)
    rw [heq]
    exact hsumB'
  have hB : Tendsto (fun N : ℕ => RNotesQseries.qPoch (-q) (q^2) N *
      (2 * ∑ n ∈ Finset.range N, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
        (RNotesQseries.qPochhammer (q^2) (N-(n+1)) * RNotesQseries.qPoch (q^2) (q^2) (N+(n+1)))))
      atTop (𝓝 (RNotes.qPochhammerInfinity (-q) (q^2) *
        (2 * ∑' n : ℕ, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
          (RNotes.qPochhammerInfinity (q^2) (q^2) * RNotes.qPochhammerInfinity (q^2) (q^2))))) :=
    hq3.mul (tendsto_const_nhds.mul hsumB)
  have htarget : (fun N : ℕ => RNotesQseries.qPoch (-q) (q^2) N *
        (1 / (RNotesQseries.qPochhammer (q^2) N)^2 +
          2 * ∑ n ∈ Finset.range N, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
            (RNotesQseries.qPochhammer (q^2) (N-(n+1)) * RNotesQseries.qPoch (q^2) (q^2) (N+(n+1)))))
        = fun N : ℕ => (RNotesQseries.qPoch (-q) (q^2) N *
            (1 / (RNotesQseries.qPochhammer (q^2) N)^2)) +
          (RNotesQseries.qPoch (-q) (q^2) N *
            (2 * ∑ n ∈ Finset.range N, (-1:ℂ)^(n+1) * q^(3*(n+1)*(n+1)) /
              (RNotesQseries.qPochhammer (q^2) (N-(n+1)) * RNotesQseries.qPoch (q^2) (q^2) (N+(n+1))))) := by
    funext N
    rw [mul_add]
  rw [htarget]
  have hsum := hA.add hB
  convert hsum using 2
  rw [tsum_neg_one_qpow_three_sq q hq1, tsum_div_const]
  field_simp

/-- Lemma 51: the bilateral limit of the finite `S_0` identity. -/
theorem S0_limit_bilateral (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    S0 q = RNotes.qPochhammerInfinity (-q) (q^2) /
      RNotes.qPochhammerInfinity (q^2) (q^2) *
      ∑' n : ℤ, (-1:ℂ)^n * q^(3*n*n) := by
  have hQ : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hP : RNotes.qPochhammerInfinity (q^2) (q^2) ≠ 0 := (qPoch_inf_ne_zero (q^2) hQ).1
  have hL := Filter.Tendsto.congr (fun N => finite_S0_identity q N hq hq1) (S0_lhs_limit q hq hq1)
  have hu := tendsto_nhds_unique hL (S0_rhs_limit q hq hq1)
  rw [div_eq_iff hP] at hu
  rw [hu]
  rw [tsum_neg_one_qpow_three_sq q hq1]
  field_simp

end
end RamanujanLostNotebook.PartI


