-- Prove2me | Definitions.hex_ba.hex_3a.Def_RNotes_P2M_PartI_entry_6_3_1_iii_aux
-- name    : RNotes_P2M_PartI_entry_6_3_1_iii_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:52:25.781336+00:00
-- url     : https://prove2.me/theorems/ba3aa2e1-1110-5098-a3ca-75ba18537148
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_3_1_iii_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_3_1_iii_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_3_1_iii_aux of the rnote repository at d8d674d3.

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_31.hex_30.Def_RNotes_P2M_PartI_entry_6_3_1_ii
import Definitions.hex_e0.hex_93.Def_RNotes_P2M_PartI_entry_6_3_1_i_aux
import Definitions.hex_da.hex_eb.Def_RNotes_P2M_PartI_lemma_6_2_2_i
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary lemmas for Entry 6.3.1(iii)

The fixed-`b` series recurrence and the continuant limit argument for
nonzero limiting partial numerators.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped BigOperators Topology

noncomputable section

private lemma e631iii_qPoch_q_ne (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    qPoch q q j ≠ 0 := by
  unfold qPoch
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have hqk : ‖q^(k+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  intro h
  have h1 : q * q^k = 1 := (sub_eq_zero.mp h).symm
  have h2 : q^(k+1) = 1 := by rw [pow_succ, mul_comm]; exact h1
  rw [h2, norm_one] at hqk
  exact lt_irrefl _ hqk

private lemma e631iii_qPoch_bq_ne (b q : ℂ)
    (hb : ∀ k : ℕ, 1 + b * q^(k+1) ≠ 0) (j : ℕ) :
    qPoch (-b*q) q j ≠ 0 := by
  unfold qPoch
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have h : 1 - (-b*q)*q^k = 1 + b*q^(k+1) := by rw [pow_succ]; ring
  rw [h]
  exact hb k

/-- The termwise identity behind the fixed-`b` series recurrence. -/
private theorem e631iii_term_step (b q s : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q^(k+1) ≠ 0) (j : ℕ) :
    ch6Term 0 b s q j - (1-b) * ch6Term 0 b (s*q) q j -
        b * ch6Term 0 b (s*q^2) q j =
      (1 - q^j) * (1 + b*q^j) * ch6Term 0 b s q j := by
  rw [ch6Term_zero, ch6Term_zero, ch6Term_zero]
  have hD : qPoch q q j * qPoch (-b*q) q j ≠ 0 :=
    mul_ne_zero (e631iii_qPoch_q_ne q hq j) (e631iii_qPoch_bq_ne b q hb j)
  rw [mul_pow, mul_pow, ← pow_mul]
  field_simp [hD]
  ring_nf

/-- The fixed-`b` series recurrence: `F(s) = (1-b) F(sq) + (b+sq) F(sq²)`,
where `F(s) = ch6G 0 b s q`. -/
theorem e631iii_rec (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q^(k+1) ≠ 0) (s : ℂ) :
    ch6G 0 b s q = (1-b) * ch6G 0 b (s*q) q + (b + s*q) * ch6G 0 b (s*q^2) q := by
  have hs0 : Summable (fun j => ch6Term 0 b s q j) := (lemma_6_2_2_i 0 b s q hq hb).1
  have hs1 : Summable (fun j => ch6Term 0 b (s*q) q j) := (lemma_6_2_2_i 0 b (s*q) q hq hb).1
  have hs2 : Summable (fun j => ch6Term 0 b (s*q^2) q j) := (lemma_6_2_2_i 0 b (s*q^2) q hq hb).1
  have hterm : ∀ j, ch6Term 0 b s q j =
      (1-b) * ch6Term 0 b (s*q) q j + b * ch6Term 0 b (s*q^2) q j +
        (1-q^j) * (1+b*q^j) * ch6Term 0 b s q j := by
    intro j
    have h := e631iii_term_step b q s hq hb j
    linear_combination h
  have hshift : ∀ k, (1-q^(k+1)) * (1+b*q^(k+1)) * ch6Term 0 b s q (k+1)
      = s*q * ch6Term 0 b (s*q^2) q k := by
    intro k
    rw [ch6Term_zero, ch6Term_zero]
    have hP : qPoch q q k ≠ 0 := e631iii_qPoch_q_ne q hq k
    have hQ : qPoch (-b*q) q k ≠ 0 := e631iii_qPoch_bq_ne b q hb k
    have hq1 : qPoch q q (k+1) = qPoch q q k * (1 - q^(k+1)) := by
      unfold qPoch
      rw [Finset.prod_range_succ]
      congr 1
      ring
    have hq2 : qPoch (-b*q) q (k+1) = qPoch (-b*q) q k * (1 + b*q^(k+1)) := by
      unfold qPoch
      rw [Finset.prod_range_succ]
      congr 1
      rw [pow_succ]
      ring
    have hA : (1:ℂ) - q^(k+1) ≠ 0 := by
      have h := e631iii_qPoch_q_ne q hq (k+1)
      rw [hq1] at h
      exact right_ne_zero_of_mul h
    have hB : (1:ℂ) + b*q^(k+1) ≠ 0 := hb k
    have hsq : (s*q^2)^k = s^k * q^(2*k) := by rw [mul_pow, ← pow_mul]
    have hpow : (k+1)^2 = 2*k + 1 + k^2 := by ring
    rw [hq1, hq2, hsq, hpow]
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff
          (mul_ne_zero (mul_ne_zero hP hA) (mul_ne_zero hQ hB)) (mul_ne_zero hP hQ)]
    ring
  have hCsum : Summable (fun j => (1-q^j) * (1+b*q^j) * ch6Term 0 b s q j) := by
    have hg : Summable (fun j => (2 * (1 + ‖b‖)) * ‖ch6Term 0 b s q j‖) :=
      hs0.norm.mul_left _
    refine Summable.of_norm_bounded hg ?_
    intro j
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h1 : ‖1-q^j‖ ≤ 2 := by
      calc
        ‖1-q^j‖ ≤ ‖1‖ + ‖q^j‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
          apply add_le_add
          · norm_num
          · rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg q) hq.le
        _ = 2 := by norm_num
    have h2 : ‖1+b*q^j‖ ≤ 1 + ‖b‖ := by
      calc
        ‖1+b*q^j‖ ≤ ‖1‖ + ‖b*q^j‖ := norm_add_le _ _
        _ = 1 + ‖b‖ * ‖q^j‖ := by rw [norm_mul, norm_one]
        _ ≤ 1 + ‖b‖ * 1 := by
          apply add_le_add
          · norm_num
          · apply mul_le_mul_of_nonneg_left
            · rw [norm_pow]
              exact pow_le_one₀ (norm_nonneg q) hq.le
            · exact norm_nonneg b
        _ = 1 + ‖b‖ := by ring
    calc
      ‖(1-q^j) * (1+b*q^j)‖ = ‖1-q^j‖ * ‖1+b*q^j‖ := by rw [norm_mul]
      _ ≤ 2 * (1 + ‖b‖) := mul_le_mul h1 h2 (by positivity) (by norm_num)
  have hsum_shift : (∑' j : ℕ, (1-q^j) * (1+b*q^j) * ch6Term 0 b s q j)
      = ∑' k : ℕ, s*q * ch6Term 0 b (s*q^2) q k := by
    rw [Summable.tsum_eq_zero_add hCsum]
    have hg0 : (1-q^0) * (1+b*q^0) * ch6Term 0 b s q 0 = 0 := by simp
    rw [hg0, zero_add]
    exact tsum_congr (fun k => hshift k)
  unfold ch6G
  have h1 : (∑' j : ℕ, ch6Term 0 b s q j)
      = ∑' j : ℕ, ((1-b) * ch6Term 0 b (s*q) q j + b * ch6Term 0 b (s*q^2) q j
          + (1-q^j) * (1+b*q^j) * ch6Term 0 b s q j) :=
    tsum_congr (fun j => hterm j)
  rw [h1]
  rw [Summable.tsum_add]
  · rw [Summable.tsum_add]
    · rw [tsum_mul_left, tsum_mul_left, hsum_shift, tsum_mul_left]
      ring
    · exact hs1.mul_left _
    · exact hs2.mul_left _
  · exact (hs1.mul_left _).add (hs2.mul_left _)
  · exact hCsum

/-- If `B (n+1) = f (n+1) - c * B n` with `f → 0` and `‖c‖ < 1`, then `B → 0`. -/
private lemma e631iii_tendsto_zero_of_rec (f B : ℕ → ℂ) (c : ℂ) (hc : ‖c‖ < 1)
    (hf : Tendsto f atTop (𝓝 0))
    (hrec : ∀ n, B (n+1) = f (n+1) - c * B n) :
    Tendsto B atTop (𝓝 0) := by
  have hr0 : 0 ≤ ‖c‖ := norm_nonneg c
  have hr1 : ‖c‖ < 1 := hc
  have hCrec : ∀ n, ‖B (n+1)‖ ≤ ‖f (n+1)‖ + ‖c‖ * ‖B n‖ := by
    intro n
    rw [hrec n]
    calc
      ‖f (n+1) - c * B n‖ ≤ ‖f (n+1)‖ + ‖c * B n‖ := norm_sub_le _ _
      _ = ‖f (n+1)‖ + ‖c‖ * ‖B n‖ := by rw [norm_mul]
  have hCbound : ∀ n, ‖B n‖ ≤
      ∑ j ∈ Finset.range n, ‖c‖^(n-1-j) * ‖f (j+1)‖ + ‖c‖^n * ‖B 0‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        ‖B (n+1)‖ ≤ ‖f (n+1)‖ + ‖c‖ * ‖B n‖ := hCrec n
        _ ≤ ‖f (n+1)‖ + ‖c‖ *
            (∑ j ∈ Finset.range n, ‖c‖^(n-1-j) * ‖f (j+1)‖ + ‖c‖^n * ‖B 0‖) := by
          apply add_le_add_right
          exact mul_le_mul_of_nonneg_left ih hr0
        _ = ∑ j ∈ Finset.range (n+1), ‖c‖^(n-j) * ‖f (j+1)‖ + ‖c‖^(n+1) * ‖B 0‖ := by
          rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, pow_zero, mul_one]
          rw [mul_add, Finset.mul_sum]
          have hsum : ∑ j ∈ Finset.range n, ‖c‖ * (‖c‖^(n-1-j) * ‖f (j+1)‖)
              = ∑ j ∈ Finset.range n, ‖c‖^(n-j) * ‖f (j+1)‖ := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjn : j < n := Finset.mem_range.mp hj
            have h : n - j = (n - 1 - j) + 1 := by omega
            rw [h, pow_succ]
            ring
          rw [hsum]
          ring
  have hconv : Tendsto (fun n => ∑ j ∈ Finset.range n, ‖c‖^(n-1-j) * ‖f (j+1)‖)
      atTop (𝓝 0) := by
    have hreindex : ∀ n, ∑ j ∈ Finset.range n, ‖c‖^(n-1-j) * ‖f (j+1)‖
        = ∑' k : ℕ, (if k < n then ‖c‖^k * ‖f (n-k)‖ else 0) := by
      intro n
      rw [tsum_eq_sum (s := Finset.range n)]
      · have hrefl : ∑ j ∈ Finset.range n, ‖c‖^(n-1-j) * ‖f (j+1)‖
            = ∑ k ∈ Finset.range n,
                ‖c‖^(n-1-(n-1-k)) * ‖f (n-1-k+1)‖ :=
          (Finset.sum_range_reflect (fun j => ‖c‖^(n-1-j) * ‖f (j+1)‖) n).symm
        rw [hrefl]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k < n := Finset.mem_range.mp hk
        have h1 : n - 1 - (n - 1 - k) = k := by omega
        have h2 : n - 1 - k + 1 = n - k := by omega
        rw [h1, h2, if_pos hk']
      · intro k hk
        simp only [Finset.mem_range, not_lt] at hk
        rw [if_neg (not_lt.mpr hk)]
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto f hf).exists_norm_le
    have hM' : ∀ n, ‖f n‖ ≤ M := fun n => hM (f n) ⟨n, rfl⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
    have hbound : Summable (fun k : ℕ => ‖c‖^k * M) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_right M
    have hab : ∀ k : ℕ, Tendsto
        (fun n : ℕ => (if k < n then ‖c‖^k * ‖f (n-k)‖ else 0)) atTop (𝓝 0) := by
      intro k
      have hidx : Tendsto (fun n : ℕ => n - k) atTop atTop :=
        tendsto_atTop_atTop.2 (fun b => ⟨b + k, fun n hn => by omega⟩)
      have hfc : Tendsto (fun n : ℕ => ‖f (n - k)‖) atTop (𝓝 0) := by
        simpa [Function.comp_def] using hf.norm.comp hidx
      have h := (tendsto_const_nhds (x := ‖c‖^k)).mul hfc
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      rw [if_pos hn]
    have hbound' : ∀ᶠ n in atTop, ∀ k : ℕ,
        ‖(if k < n then ‖c‖^k * ‖f (n-k)‖ else 0)‖ ≤ ‖c‖^k * M := by
      filter_upwards with n
      intro k
      by_cases hk : k < n
      · rw [if_pos hk, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (pow_nonneg hr0 k) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hM' (n-k)) (pow_nonneg hr0 k)
      · rw [if_neg hk, norm_zero]
        exact mul_nonneg (pow_nonneg hr0 k) hM0
    have h := tendsto_tsum_of_dominated_convergence hbound hab hbound'
    rw [tsum_zero] at h
    refine h.congr' ?_
    filter_upwards with n
    exact (hreindex n).symm
  have hpow : Tendsto (fun n => ‖c‖^n * ‖B 0‖) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ‖B 0‖)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    simp only [mul_zero] at h
    simpa [mul_comm] using h
  have hD : Tendsto (fun n =>
      ∑ j ∈ Finset.range n, ‖c‖^(n-1-j) * ‖f (j+1)‖ + ‖c‖^n * ‖B 0‖) atTop (𝓝 0) := by
    simpa using hconv.add hpow
  exact squeeze_zero_norm hCbound hD

/-- Continuants for the fixed-`b` continued fraction. -/
private abbrev e631iiiS (b l q : ℂ) (n : ℕ) :=
  ch6Continuants (fun n => b + l*q^n) (fun _ => 1-b) n

/-- The stable combination `X_n + b X_{n-1}`. -/
private abbrev e631iiiE (b l q : ℂ) (n : ℕ) : ℂ :=
  (e631iiiS b l q n).1.2 + b * (e631iiiS b l q n).1.1

private theorem e631iiiS_step (b l q : ℂ) (n : ℕ) :
    e631iiiS b l q (n+1) =
      (((e631iiiS b l q n).1.2,
        (1-b)*(e631iiiS b l q n).1.2 + (b + l*q^(n+1))*(e631iiiS b l q n).1.1),
       ((e631iiiS b l q n).2.2,
        (1-b)*(e631iiiS b l q n).2.2 + (b + l*q^(n+1))*(e631iiiS b l q n).2.1)) := by
  change ch6Continuants (fun n => b + l*q^n) (fun _ => 1-b) (n+1) = _
  rw [ch6Continuants]

private theorem e631iiiE_rec (b l q : ℂ) (n : ℕ) :
    e631iiiE b l q (n+1) = e631iiiE b l q n + l*q^(n+1) * (e631iiiS b l q n).1.1 := by
  unfold e631iiiE
  rw [e631iiiS_step]
  simp only [Prod.fst, Prod.snd]
  ring

/-- The stable combination for the denominator continuant. -/
private abbrev e631iiiF (b l q : ℂ) (n : ℕ) : ℂ :=
  (e631iiiS b l q n).2.2 + b * (e631iiiS b l q n).2.1

private theorem e631iiiF_rec (b l q : ℂ) (n : ℕ) :
    e631iiiF b l q (n+1) = e631iiiF b l q n + l*q^(n+1) * (e631iiiS b l q n).2.1 := by
  unfold e631iiiF
  rw [e631iiiS_step]
  simp only [Prod.fst, Prod.snd]
  ring

/-- The geometric product majorant for the continuant bounds. -/
private def e631iiiM (b l q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 + ‖l‖*‖q‖^(j+1)/(1-‖b‖))

private theorem e631iiiM_pos (b l q : ℂ) (hb : ‖b‖ < 1) (n : ℕ) :
    0 < e631iiiM b l q n := by
  unfold e631iiiM
  apply Finset.prod_pos
  intro j hj
  positivity

private theorem e631iiiM_mono (b l q : ℂ) (hb : ‖b‖ < 1) (n : ℕ) :
    e631iiiM b l q n ≤ e631iiiM b l q (n+1) := by
  unfold e631iiiM
  rw [Finset.prod_range_succ]
  apply le_mul_of_one_le_right (le_of_lt (e631iiiM_pos b l q hb n))
  exact le_add_of_nonneg_right (by positivity)

private theorem e631iii_bound (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (n : ℕ) :
    ‖e631iiiE b l q n‖ ≤ e631iiiM b l q n ∧
    (1 - ‖b‖) * ‖(e631iiiS b l q n).1.2‖ ≤ e631iiiM b l q n ∧
    (1 - ‖b‖) * ‖(e631iiiS b l q n).1.1‖ ≤ e631iiiM b l q n := by
  have hs : 0 < 1 - ‖b‖ := by linarith
  induction n with
  | zero =>
    constructor
    · simp [e631iiiE, e631iiiS, ch6Continuants, e631iiiM]
    · constructor
      · simp only [e631iiiS, ch6Continuants, Prod.fst, Prod.snd, e631iiiM,
          Finset.prod_range_zero, norm_one]
        have h : ‖(1:ℂ) - b‖ ≤ 1 + ‖b‖ := by
          calc
            ‖(1:ℂ) - b‖ ≤ ‖1‖ + ‖b‖ := norm_sub_le _ _
            _ = 1 + ‖b‖ := by rw [norm_one]
        nlinarith [norm_nonneg b, hb]
      · simp [e631iiiS, ch6Continuants, e631iiiM]
  | succ n ih =>
    have hMn : 0 ≤ e631iiiM b l q n := le_of_lt (e631iiiM_pos b l q hb n)
    have hMmono := e631iiiM_mono b l q hb n
    have hE := ih.1
    have hX := ih.2.1
    have hA := ih.2.2
    have hstep : e631iiiM b l q (n+1) =
        e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)) := by
      unfold e631iiiM
      rw [Finset.prod_range_succ]
    have hE1 : ‖e631iiiE b l q (n+1)‖ ≤ e631iiiM b l q (n+1) := by
      rw [e631iiiE_rec, hstep]
      calc
        ‖e631iiiE b l q n + l*q^(n+1) * (e631iiiS b l q n).1.1‖
          ≤ ‖e631iiiE b l q n‖ + ‖l*q^(n+1) * (e631iiiS b l q n).1.1‖ := norm_add_le _ _
        _ = ‖e631iiiE b l q n‖ + ‖l‖*‖q‖^(n+1) * ‖(e631iiiS b l q n).1.1‖ := by
          rw [norm_mul, norm_mul, norm_pow]
        _ ≤ e631iiiM b l q n + ‖l‖*‖q‖^(n+1) * (e631iiiM b l q n / (1-‖b‖)) := by
          apply add_le_add hE
          apply mul_le_mul_of_nonneg_left
          · rw [le_div_iff₀ hs]
            simpa [mul_comm] using hA
          · positivity
        _ = e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)) := by
          field_simp [hs.ne']
    have hX1 : (1 - ‖b‖) * ‖(e631iiiS b l q (n+1)).1.2‖
        ≤ e631iiiM b l q (n+1) := by
      have hXeq : (e631iiiS b l q (n+1)).1.2 =
          e631iiiE b l q (n+1) - b * (e631iiiS b l q n).1.2 := by
        unfold e631iiiE
        rw [e631iiiS_step]
        simp only [Prod.fst, Prod.snd]
        ring
      rw [hXeq, hstep]
      have h1 : (1 - ‖b‖) * ‖e631iiiE b l q (n+1) - b * (e631iiiS b l q n).1.2‖
          ≤ (1 - ‖b‖) * (‖e631iiiE b l q (n+1)‖ + ‖b‖ * ‖(e631iiiS b l q n).1.2‖) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hs)
        calc
          ‖e631iiiE b l q (n+1) - b * (e631iiiS b l q n).1.2‖
            ≤ ‖e631iiiE b l q (n+1)‖ + ‖b * (e631iiiS b l q n).1.2‖ := norm_sub_le _ _
          _ = ‖e631iiiE b l q (n+1)‖ + ‖b‖ * ‖(e631iiiS b l q n).1.2‖ := by rw [norm_mul]
      have hE1' : ‖e631iiiE b l q (n+1)‖ ≤
          e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)) := by
        rw [← hstep]
        exact hE1
      have h2 : (1 - ‖b‖) * (‖e631iiiE b l q (n+1)‖ + ‖b‖ * ‖(e631iiiS b l q n).1.2‖)
          ≤ (1 - ‖b‖) * (e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)))
            + (1 - ‖b‖) * (‖b‖ * ‖(e631iiiS b l q n).1.2‖) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hE1' (le_of_lt hs)) le_rfl
      have h3 : (1 - ‖b‖) * (e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)))
            + (1 - ‖b‖) * (‖b‖ * ‖(e631iiiS b l q n).1.2‖)
          ≤ e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)) := by
        have ht : 0 ≤ ‖l‖*‖q‖^(n+1)/(1-‖b‖) := by positivity
        have hbX : ‖b‖ * ((1 - ‖b‖) * ‖(e631iiiS b l q n).1.2‖)
            ≤ ‖b‖ * e631iiiM b l q n :=
          mul_le_mul_of_nonneg_left hX (norm_nonneg b)
        have hbMt : 0 ≤ ‖b‖ * e631iiiM b l q n * (‖l‖*‖q‖^(n+1)/(1-‖b‖)) :=
          mul_nonneg (mul_nonneg (norm_nonneg b) hMn) ht
        nlinarith [hbX, hbMt]
      exact h1.trans (h2.trans h3)
    have hA1 : (1 - ‖b‖) * ‖(e631iiiS b l q (n+1)).1.1‖
        ≤ e631iiiM b l q (n+1) := by
      rw [e631iiiS_step]
      simp only [Prod.fst, Prod.snd]
      rw [hstep]
      exact hX.trans (by
        have h1 : 0 ≤ ‖l‖*‖q‖^(n+1)/(1-‖b‖) := by positivity
        nlinarith [hMn, h1])
    exact ⟨hE1, hX1, hA1⟩

/-- The same bounds for the denominator continuant. -/
private theorem e631iii_bound2 (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (n : ℕ) :
    ‖e631iiiF b l q n‖ ≤ e631iiiM b l q n ∧
    (1 - ‖b‖) * ‖(e631iiiS b l q n).2.2‖ ≤ e631iiiM b l q n ∧
    (1 - ‖b‖) * ‖(e631iiiS b l q n).2.1‖ ≤ e631iiiM b l q n := by
  have hs : 0 < 1 - ‖b‖ := by linarith
  induction n with
  | zero =>
    constructor
    · simp [e631iiiF, e631iiiS, ch6Continuants, e631iiiM]
    · constructor
      · simp only [e631iiiS, ch6Continuants, Prod.fst, Prod.snd, e631iiiM,
          Finset.prod_range_zero, norm_one]
        have h : ‖(1:ℂ) - b‖ ≤ 1 + ‖b‖ := by
          calc
            ‖(1:ℂ) - b‖ ≤ ‖1‖ + ‖b‖ := norm_sub_le _ _
            _ = 1 + ‖b‖ := by rw [norm_one]
        nlinarith [norm_nonneg b, hb]
      · simp [e631iiiS, ch6Continuants, e631iiiM]
  | succ n ih =>
    have hMn : 0 ≤ e631iiiM b l q n := le_of_lt (e631iiiM_pos b l q hb n)
    have hMmono := e631iiiM_mono b l q hb n
    have hE := ih.1
    have hX := ih.2.1
    have hA := ih.2.2
    have hstep : e631iiiM b l q (n+1) =
        e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)) := by
      unfold e631iiiM
      rw [Finset.prod_range_succ]
    have hE1 : ‖e631iiiF b l q (n+1)‖ ≤ e631iiiM b l q (n+1) := by
      rw [e631iiiF_rec, hstep]
      calc
        ‖e631iiiF b l q n + l*q^(n+1) * (e631iiiS b l q n).2.1‖
          ≤ ‖e631iiiF b l q n‖ + ‖l*q^(n+1) * (e631iiiS b l q n).2.1‖ := norm_add_le _ _
        _ = ‖e631iiiF b l q n‖ + ‖l‖*‖q‖^(n+1) * ‖(e631iiiS b l q n).2.1‖ := by
          rw [norm_mul, norm_mul, norm_pow]
        _ ≤ e631iiiM b l q n + ‖l‖*‖q‖^(n+1) * (e631iiiM b l q n / (1-‖b‖)) := by
          apply add_le_add hE
          apply mul_le_mul_of_nonneg_left
          · rw [le_div_iff₀ hs]
            simpa [mul_comm] using hA
          · positivity
        _ = e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)) := by
          field_simp [hs.ne']
    have hX1 : (1 - ‖b‖) * ‖(e631iiiS b l q (n+1)).2.2‖
        ≤ e631iiiM b l q (n+1) := by
      have hXeq : (e631iiiS b l q (n+1)).2.2 =
          e631iiiF b l q (n+1) - b * (e631iiiS b l q n).2.2 := by
        unfold e631iiiF
        rw [e631iiiS_step]
        simp only [Prod.fst, Prod.snd]
        ring
      rw [hXeq, hstep]
      have h1 : (1 - ‖b‖) * ‖e631iiiF b l q (n+1) - b * (e631iiiS b l q n).2.2‖
          ≤ (1 - ‖b‖) * (‖e631iiiF b l q (n+1)‖ + ‖b‖ * ‖(e631iiiS b l q n).2.2‖) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hs)
        calc
          ‖e631iiiF b l q (n+1) - b * (e631iiiS b l q n).2.2‖
            ≤ ‖e631iiiF b l q (n+1)‖ + ‖b * (e631iiiS b l q n).2.2‖ := norm_sub_le _ _
          _ = ‖e631iiiF b l q (n+1)‖ + ‖b‖ * ‖(e631iiiS b l q n).2.2‖ := by rw [norm_mul]
      have hE1' : ‖e631iiiF b l q (n+1)‖ ≤
          e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)) := by
        rw [← hstep]
        exact hE1
      have h2 : (1 - ‖b‖) * (‖e631iiiF b l q (n+1)‖ + ‖b‖ * ‖(e631iiiS b l q n).2.2‖)
          ≤ (1 - ‖b‖) * (e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)))
            + (1 - ‖b‖) * (‖b‖ * ‖(e631iiiS b l q n).2.2‖) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hE1' (le_of_lt hs)) le_rfl
      have h3 : (1 - ‖b‖) * (e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)))
            + (1 - ‖b‖) * (‖b‖ * ‖(e631iiiS b l q n).2.2‖)
          ≤ e631iiiM b l q n * (1 + ‖l‖*‖q‖^(n+1)/(1-‖b‖)) := by
        have ht : 0 ≤ ‖l‖*‖q‖^(n+1)/(1-‖b‖) := by positivity
        have hbX : ‖b‖ * ((1 - ‖b‖) * ‖(e631iiiS b l q n).2.2‖)
            ≤ ‖b‖ * e631iiiM b l q n :=
          mul_le_mul_of_nonneg_left hX (norm_nonneg b)
        have hbMt : 0 ≤ ‖b‖ * e631iiiM b l q n * (‖l‖*‖q‖^(n+1)/(1-‖b‖)) :=
          mul_nonneg (mul_nonneg (norm_nonneg b) hMn) ht
        nlinarith [hbX, hbMt]
      exact h1.trans (h2.trans h3)
    have hA1 : (1 - ‖b‖) * ‖(e631iiiS b l q (n+1)).2.1‖
        ≤ e631iiiM b l q (n+1) := by
      rw [e631iiiS_step]
      simp only [Prod.fst, Prod.snd]
      rw [hstep]
      exact hX.trans (by
        have h1 : 0 ≤ ‖l‖*‖q‖^(n+1)/(1-‖b‖) := by positivity
        nlinarith [hMn, h1])
    exact ⟨hE1, hX1, hA1⟩

private theorem e631iiiM_bound (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, e631iiiM b l q n ≤ C := by
  have hs : 0 < 1 - ‖b‖ := by linarith
  have hgeo : Summable (fun j : ℕ => ‖q‖^(j+1)) := by
    have h := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖
    refine h.congr (fun j => ?_)
    rw [pow_succ]
    ring
  have hsum : Summable (fun j : ℕ => ‖(‖l‖*‖q‖^(j+1)/(1-‖b‖) : ℝ)‖) := by
    have h := hgeo.mul_left (‖l‖/(1-‖b‖))
    refine h.congr (fun j => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  have hmult : Multipliable (fun j : ℕ => (1 + ‖l‖*‖q‖^(j+1)/(1-‖b‖))) :=
    multipliable_one_add_of_summable hsum
  have htend : Tendsto (e631iiiM b l q) atTop
      (𝓝 (∏' j : ℕ, (1 + ‖l‖*‖q‖^(j+1)/(1-‖b‖)))) :=
    hmult.tendsto_prod_tprod_nat
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto (e631iiiM b l q) htend).exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨0, rfl⟩)
  refine ⟨C, hC0, fun n => ?_⟩
  have h := hC _ ⟨n, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (e631iiiM_pos b l q hb n))] at h
  exact h

/-- The stable combination `X_n + b X_{n-1}` tends to `T 0`. -/
private theorem e631iiiE_lim (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q^(k+1) ≠ 0) (hbsmall : ‖b‖ < 1) :
    Tendsto (e631iiiE b l q) atTop (𝓝 (ch6G 0 b l q)) := by
  have hT : Tendsto (fun n => ch6G 0 b (l*q^n) q) atTop (𝓝 1) :=
    ch6G_tail_tendsto b l q hq hb
  have hT1 : Tendsto (fun n => ch6G 0 b (l*q^(n+1)) q) atTop (𝓝 1) :=
    hT.comp (tendsto_atTop_atTop.2 fun N => ⟨N, fun n hn => by omega⟩)
  have hT2 : Tendsto (fun n => ch6G 0 b (l*q^(n+2)) q) atTop (𝓝 1) :=
    hT.comp (tendsto_atTop_atTop.2 fun N => ⟨N, fun n hn => by omega⟩)
  have hrec : ∀ n, ch6G 0 b (l*q^n) q = (1-b) * ch6G 0 b (l*q^(n+1)) q +
      (b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q := by
    intro n
    have h := e631iii_rec b l q hq hb (l*q^n)
    have h1 : (l*q^n)*q = l*q^(n+1) := by rw [pow_succ]; ring
    have h2 : (l*q^n)*q^2 = l*q^(n+2) := by rw [pow_succ, pow_succ]; ring
    rw [h1, h2] at h
    exact h
  have hinv : ∀ n, e631iiiE b l q n * ch6G 0 b (l*q^(n+1)) q +
      (e631iiiS b l q n).1.1 * ((b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q
        - b * ch6G 0 b (l*q^(n+1)) q) = ch6G 0 b l q := by
    intro n
    have h := (ch6_continuant_invariant (fun n => b + l*q^n) (fun _ => 1-b)
      (fun n => ch6G 0 b (l*q^n) q) hrec n).1
    simp only [pow_zero, mul_one] at h
    simp only [e631iiiE, e631iiiS]
    rw [← h]
    ring
  obtain ⟨C, hC0, hC⟩ := e631iiiM_bound b l q hq hbsmall
  have hbound := e631iii_bound b l q hq hbsmall
  have hA_bound : ∀ n, ‖(e631iiiS b l q n).1.1‖ ≤ C / (1 - ‖b‖) := by
    intro n
    have h := (hbound n).2.2
    rw [le_div_iff₀ (by linarith : 0 < 1 - ‖b‖)]
    simpa [mul_comm] using h.trans (hC n)
  have hqp : Tendsto (fun n : ℕ => q^(n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  have hD : Tendsto (fun n => (b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q
      - b * ch6G 0 b (l*q^(n+1)) q) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := b)).add (hqp.const_mul l)).mul hT2).sub
      ((tendsto_const_nhds (x := b)).mul hT1)
    simpa using h
  have herr : Tendsto (fun n => (e631iiiS b l q n).1.1 *
      ((b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q - b * ch6G 0 b (l*q^(n+1)) q))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => C / (1 - ‖b‖) *
      ‖(b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q - b * ch6G 0 b (l*q^(n+1)) q‖)
    · intro n
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA_bound n) (norm_nonneg _)
    · have h := hD.norm.const_mul (C / (1 - ‖b‖))
      rwa [norm_zero, mul_zero] at h
  have hE_eq : ∀ᶠ n in atTop, (ch6G 0 b l q - (e631iiiS b l q n).1.1 *
        ((b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q - b * ch6G 0 b (l*q^(n+1)) q)) /
        ch6G 0 b (l*q^(n+1)) q = e631iiiE b l q n := by
    filter_upwards [hT1.eventually_ne (one_ne_zero : (1:ℂ) ≠ 0)] with n hn
    rw [div_eq_iff hn, ← hinv n]
    ring
  have hnum : Tendsto (fun n => ch6G 0 b l q - (e631iiiS b l q n).1.1 *
      ((b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q - b * ch6G 0 b (l*q^(n+1)) q))
      atTop (𝓝 (ch6G 0 b l q)) := by
    have h := (tendsto_const_nhds (x := ch6G 0 b l q)).sub herr
    rwa [sub_zero] at h
  have hlim := hnum.div hT1 (one_ne_zero : (1:ℂ) ≠ 0)
  rw [div_one] at hlim
  exact hlim.congr' hE_eq

/-- The denominator stable combination `Y_n + b Y_{n-1}` tends to `T 1`. -/
private theorem e631iiiF_lim (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q^(k+1) ≠ 0) (hbsmall : ‖b‖ < 1) :
    Tendsto (e631iiiF b l q) atTop (𝓝 (ch6G 0 b (l*q) q)) := by
  have hT : Tendsto (fun n => ch6G 0 b (l*q^n) q) atTop (𝓝 1) :=
    ch6G_tail_tendsto b l q hq hb
  have hT1 : Tendsto (fun n => ch6G 0 b (l*q^(n+1)) q) atTop (𝓝 1) :=
    hT.comp (tendsto_atTop_atTop.2 fun N => ⟨N, fun n hn => by omega⟩)
  have hT2 : Tendsto (fun n => ch6G 0 b (l*q^(n+2)) q) atTop (𝓝 1) :=
    hT.comp (tendsto_atTop_atTop.2 fun N => ⟨N, fun n hn => by omega⟩)
  have hrec : ∀ n, ch6G 0 b (l*q^n) q = (1-b) * ch6G 0 b (l*q^(n+1)) q +
      (b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q := by
    intro n
    have h := e631iii_rec b l q hq hb (l*q^n)
    have h1 : (l*q^n)*q = l*q^(n+1) := by rw [pow_succ]; ring
    have h2 : (l*q^n)*q^2 = l*q^(n+2) := by rw [pow_succ, pow_succ]; ring
    rw [h1, h2] at h
    exact h
  have hinv : ∀ n, e631iiiF b l q n * ch6G 0 b (l*q^(n+1)) q +
      (e631iiiS b l q n).2.1 * ((b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q
        - b * ch6G 0 b (l*q^(n+1)) q) = ch6G 0 b (l*q) q := by
    intro n
    have h := (ch6_continuant_invariant (fun n => b + l*q^n) (fun _ => 1-b)
      (fun n => ch6G 0 b (l*q^n) q) hrec n).2
    simp only [pow_one, mul_one] at h
    simp only [e631iiiF, e631iiiS]
    rw [← h]
    ring
  obtain ⟨C, hC0, hC⟩ := e631iiiM_bound b l q hq hbsmall
  have hbound := e631iii_bound2 b l q hq hbsmall
  have hA_bound : ∀ n, ‖(e631iiiS b l q n).2.1‖ ≤ C / (1 - ‖b‖) := by
    intro n
    have h := (hbound n).2.2
    rw [le_div_iff₀ (by linarith : 0 < 1 - ‖b‖)]
    simpa [mul_comm] using h.trans (hC n)
  have hqp : Tendsto (fun n : ℕ => q^(n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  have hD : Tendsto (fun n => (b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q
      - b * ch6G 0 b (l*q^(n+1)) q) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := b)).add (hqp.const_mul l)).mul hT2).sub
      ((tendsto_const_nhds (x := b)).mul hT1)
    simpa using h
  have herr : Tendsto (fun n => (e631iiiS b l q n).2.1 *
      ((b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q - b * ch6G 0 b (l*q^(n+1)) q))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => C / (1 - ‖b‖) *
      ‖(b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q - b * ch6G 0 b (l*q^(n+1)) q‖)
    · intro n
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA_bound n) (norm_nonneg _)
    · have h := hD.norm.const_mul (C / (1 - ‖b‖))
      rwa [norm_zero, mul_zero] at h
  have hE_eq : ∀ᶠ n in atTop, (ch6G 0 b (l*q) q - (e631iiiS b l q n).2.1 *
        ((b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q - b * ch6G 0 b (l*q^(n+1)) q)) /
        ch6G 0 b (l*q^(n+1)) q = e631iiiF b l q n := by
    filter_upwards [hT1.eventually_ne (one_ne_zero : (1:ℂ) ≠ 0)] with n hn
    rw [div_eq_iff hn, ← hinv n]
    ring
  have hnum : Tendsto (fun n => ch6G 0 b (l*q) q - (e631iiiS b l q n).2.1 *
      ((b + l*q^(n+1)) * ch6G 0 b (l*q^(n+2)) q - b * ch6G 0 b (l*q^(n+1)) q))
      atTop (𝓝 (ch6G 0 b (l*q) q)) := by
    have h := (tendsto_const_nhds (x := ch6G 0 b (l*q) q)).sub herr
    rwa [sub_zero] at h
  have hlim := hnum.div hT1 (one_ne_zero : (1:ℂ) ≠ 0)
  rw [div_one] at hlim
  exact hlim.congr' hE_eq

/-- The numerator continuant tends to `T 0 / (1+b)`. -/
theorem e631iiiX_lim (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q^(k+1) ≠ 0) (hbsmall : ‖b‖ < 1) :
    Tendsto (fun n => (e631iiiS b l q n).1.2) atTop
      (𝓝 (ch6G 0 b l q / (1+b))) := by
  have hE := e631iiiE_lim b l q hq hb hbsmall
  have hE0 : Tendsto (fun n => e631iiiE b l q n - ch6G 0 b l q) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 hE
  have h1b : (1:ℂ) + b ≠ 0 := by
    intro h
    have hb1 : b = -1 := by linear_combination h
    rw [hb1, norm_neg, norm_one] at hbsmall
    linarith
  have hrec : ∀ n, (e631iiiS b l q (n+1)).1.2 - ch6G 0 b l q / (1+b) =
      (e631iiiE b l q (n+1) - ch6G 0 b l q) - b *
        ((e631iiiS b l q n).1.2 - ch6G 0 b l q / (1+b)) := by
    intro n
    have hEeq : e631iiiE b l q (n+1) =
        (e631iiiS b l q (n+1)).1.2 + b * (e631iiiS b l q n).1.2 := by
      unfold e631iiiE
      rw [e631iiiS_step]
    rw [hEeq]
    field_simp [h1b]
    ring
  have hlim := e631iii_tendsto_zero_of_rec (fun n => e631iiiE b l q n - ch6G 0 b l q)
    (fun n => (e631iiiS b l q n).1.2 - ch6G 0 b l q / (1+b)) b hbsmall hE0 hrec
  exact tendsto_sub_nhds_zero_iff.1 hlim

/-- The denominator continuant tends to `T 1 / (1+b)`. -/
theorem e631iiiY_lim (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q^(k+1) ≠ 0) (hbsmall : ‖b‖ < 1) :
    Tendsto (fun n => (e631iiiS b l q n).2.2) atTop
      (𝓝 (ch6G 0 b (l*q) q / (1+b))) := by
  have hF := e631iiiF_lim b l q hq hb hbsmall
  have hF0 : Tendsto (fun n => e631iiiF b l q n - ch6G 0 b (l*q) q) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 hF
  have h1b : (1:ℂ) + b ≠ 0 := by
    intro h
    have hb1 : b = -1 := by linear_combination h
    rw [hb1, norm_neg, norm_one] at hbsmall
    linarith
  have hrec : ∀ n, (e631iiiS b l q (n+1)).2.2 - ch6G 0 b (l*q) q / (1+b) =
      (e631iiiF b l q (n+1) - ch6G 0 b (l*q) q) - b *
        ((e631iiiS b l q n).2.2 - ch6G 0 b (l*q) q / (1+b)) := by
    intro n
    have hFeq : e631iiiF b l q (n+1) =
        (e631iiiS b l q (n+1)).2.2 + b * (e631iiiS b l q n).2.2 := by
      unfold e631iiiF
      rw [e631iiiS_step]
    rw [hFeq]
    field_simp [h1b]
    ring
  have hlim := e631iii_tendsto_zero_of_rec (fun n => e631iiiF b l q n - ch6G 0 b (l*q) q)
    (fun n => (e631iiiS b l q n).2.2 - ch6G 0 b (l*q) q / (1+b)) b hbsmall hF0 hrec
  exact tendsto_sub_nhds_zero_iff.1 hlim

end
end RamanujanLostNotebook.PartI


