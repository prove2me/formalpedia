-- Prove2me | Definitions.hex_4a.hex_68.Def_RNotes_PartI_Chapter02_T2ProductBounds
-- name    : RNotes_PartI_Chapter02_T2ProductBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T01:41:02.675763+00:00
-- url     : https://prove2.me/theorems/4a680cf8-8b97-5dde-b96d-f837d75a5450
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.T2ProductBounds
-- statement:
--   Support module `RNotes.PartI.Chapter02.T2ProductBounds` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.T2ProductBounds of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Bounds for the t₂ product χ(-q^{1/5})/χ(-q^5)

This file provides bounds for the Euler product ratio appearing in t₂(q),
used in the refutation of Entry 2.6.1's literal statement (Q16944).

The bounds use finite-product estimates and geometric-series convergence.
-/

set_option linter.unusedSimpArgs false

namespace RNotes.PartI.Chapter02.T2ProductBounds

open Filter

/-- Local definition of t₂ for bounds computation. -/
noncomputable def t2_local (q : ℝ) : ℝ :=
  q ^ ((1 : ℝ) / 5) * chi (-(q ^ ((1 : ℝ) / 5))) / chi (-q ^ 5)

/-- The Euler product X(r) = (r; r²)_∞ for r = q^(1/5). -/
private noncomputable def X (r : ℝ) : ℝ := chi (-r)

/-- Positive base for r = q^(1/5) with 0 < q < 1. -/
private theorem r_pos (q : ℝ) (h0 : 0 < q) : 0 < q ^ ((1:ℝ)/5) :=
  Real.rpow_pos_of_pos h0 _

/-- r < 1 for 0 < q < 1. -/
private theorem r_lt_one (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    q ^ ((1:ℝ)/5) < 1 := by
  apply Real.rpow_lt_one (by linarith) h1 (by norm_num)

/-- X(r) > 0 for 0 < r < 1. -/
private theorem X_pos (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : 0 < X r := by
  simp only [X, chi_neg]
  have h_r : |r| < 1 := by rw [abs_of_pos h0]; exact h1
  have h_r2 : |r ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) h_r (by norm_num)
  exact qPochR_pos r (r ^ 2) h_r h_r2

/-- The prefix product ∏_{i=0}^{n-1} (1 - r^{2i+1}). -/
private noncomputable def xp (r : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - r ^ (2 * i + 1))

/-- xp r n > 0 for 0 < r < 1. -/
private theorem xp_pos (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) : 0 < xp r n := by
  unfold xp
  exact Finset.prod_pos fun i _ => sub_pos.mpr (pow_lt_one₀ h0.le h1 (by omega))

/-- xp r n ≤ 1 for 0 < r < 1. -/
private theorem xp_le_one (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) : xp r n ≤ 1 := by
  induction n with
  | zero => simp [xp]
  | succ n ih =>
    rw [xp, Finset.prod_range_succ]
    change xp r n * (1 - r ^ (2 * n + 1)) ≤ 1
    have hp := xp_pos r h0 h1 n
    calc
      _ ≤ xp r n * 1 := mul_le_mul_of_nonneg_left
        (sub_le_self _ (pow_nonneg h0.le _)) hp.le
      _ ≤ _ := by simpa using ih

/-- xp r is antitone in n for 0 < r < 1. -/
private theorem xp_anti_nat (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    Antitone (xp r) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [xp, Finset.prod_range_succ]
  change xp r n * (1 - r ^ (2 * n + 1)) ≤ xp r n
  simpa using mul_le_mul_of_nonneg_left
    (sub_le_self (1 : ℝ) (pow_nonneg h0.le (2 * n + 1)))
    (xp_pos r h0 h1 n).le

/-- xp r n → X r as n → ∞. -/
private theorem xp_limit (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    Tendsto (xp r) atTop (nhds (X r)) := by
  have hpow (i : ℕ) : r ^ (2 * i + 1) = r * (r ^ 2) ^ i := by
    calc
      _ = r ^ (2 * i) * r := pow_succ _ _
      _ = _ := by rw [pow_mul]; ring
  have h := (qPochR_multipliable r (r ^ 2) (by
    rw [abs_of_pos (pow_pos h0 2)]
    exact pow_lt_one₀ h0.le h1 (by norm_num))).hasProd.tendsto_prod_nat
  have hseq : xp r = (fun n : ℕ =>
      ∏ i ∈ Finset.range n, (1 - r * (r ^ 2) ^ i)) := by
    funext n
    unfold xp
    apply Finset.prod_congr rfl
    intro i hi
    rw [hpow i]
  rw [hseq]
  simpa only [X, chi_neg, qPochR] using h

/-- X(r) ≤ (1-r)(1-r³)(1-r⁵) for 0 < r < 1 (truncating the infinite product). -/
private theorem X_upper3 (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    X r ≤ (1-r) * (1-r^3) * (1-r^5) := by
  have h : X r ≤ xp r 3 :=
    le_of_tendsto (xp_limit r h0 h1)
      ((eventually_ge_atTop 3).mono fun n hn => xp_anti_nat r h0 h1 hn)
  have h3 : xp r 3 = (1-r) * (1-r^3) * (1-r^5) := by
    norm_num [xp, Finset.prod_range_succ]
  rw [← h3]
  exact h

/-- 1 - ∑_{i=0}^{n-1} r^{2i+1} ≤ xp r n for 0 < r < 1. -/
private theorem xp_lower_sum (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) :
    1 - (∑ i ∈ Finset.range n, r ^ (2 * i + 1)) ≤ xp r n := by
  induction n with
  | zero => simp [xp]
  | succ n ih =>
    rw [Finset.sum_range_succ, xp, Finset.prod_range_succ]
    change 1 - ((∑ i ∈ Finset.range n, r ^ (2 * i + 1)) + r ^ (2 * n + 1)) ≤
      xp r n * (1 - r ^ (2 * n + 1))
    have hh := mul_le_mul_of_nonneg_right (xp_le_one r h0 h1 n)
      (pow_nonneg h0.le (2 * n + 1))
    nlinarith

/-- Lower bound for X(r) using geometric series. -/
private theorem X_lower_gen (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    1 - r / (1 - r ^ 2) ≤ X r := by
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hgeom := summable_geometric_of_lt_one (pow_nonneg h0.le 2) hr2
  have hs : Summable (fun i : ℕ => r ^ (2 * i + 1)) := by
    refine (hgeom.mul_left r).congr ?_
    intro i
    calc
      r * (r ^ 2) ^ i = (r ^ 2) ^ i * r := mul_comm _ _
      _ = r ^ (2 * i) * r := by rw [pow_mul]
      _ = r ^ (2 * i + 1) := (pow_succ _ _).symm
  have hsum : (∑' i : ℕ, r ^ (2 * i + 1)) = r / (1 - r ^ 2) := by
    calc
      _ = ∑' i : ℕ, r * (r ^ 2) ^ i := by
        apply tsum_congr
        intro i
        rw [pow_add, pow_mul]
        ring
      _ = r * (∑' i : ℕ, (r ^ 2) ^ i) := by rw [tsum_mul_left]
      _ = _ := by rw [tsum_geometric_of_lt_one (pow_nonneg h0.le 2) hr2]; ring
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (xp_limit r h0 h1)
  apply Eventually.of_forall
  intro n
  have hle := hs.sum_le_tsum (Finset.range n) (fun i _ => pow_nonneg h0.le _)
  rw [hsum] at hle
  exact (sub_le_sub_left hle 1).trans (xp_lower_sum r h0 h1 n)

/-- Lower bound for X(s) = (s; s²)_∞ when s is small: X(s) ≥ 1 - s/(1 - s²) > 999/1000 for s ≤ 1/2000.
(Until 2026-12-03 this was stated for every 0 < q < 1 about X(q^5), which is false at q = 1/2.) -/
private theorem X_lower (s : ℝ) (h0 : 0 < s) (h1 : s ≤ 1/2000) :
    999/1000 < X s := by
  have hs1 : s < 1 := by linarith only [h1]
  have hs2 : s ^ 2 ≤ s := by
    calc
      s ^ 2 = s * s := by ring
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left hs1.le h0.le
      _ = s := mul_one _
  have hs2' : s ^ 2 ≤ (1 : ℝ) / 2000 := hs2.trans h1
  have hd : 0 < 1 - s ^ 2 := by linarith only [hs2']
  have hfrac : s / (1 - s ^ 2) ≤ (1 : ℝ) / 1500 := by
    apply (div_le_iff₀ hd).2
    linarith only [h1, hs2']
  have hbound := X_lower_gen s h0 hs1
  linarith only [hbound, hfrac]

/-- t₂(q) < 1/5 at q = 1/20 (using local definition). -/
theorem t2_small_at_1_20 : t2_local (1/20 : ℝ) < 1/5 := by
  let q : ℝ := 1/20
  let r := q ^ ((1:ℝ)/5)
  have h0 : 0 < q := by norm_num [q]
  have h1 : q < 1 := by norm_num [q]
  have hr0 : 0 < r := r_pos q h0
  have hr5 : r^5 = q := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  have hrlo : (109:ℝ)/200 < r := by
    by_contra! hn
    have hh := pow_le_pow_left₀ hr0.le hn 5
    rw [hr5] at hh
    norm_num [q] at hh
  have hr1 : r < 1 := by
    by_contra! h
    have hp : 1 ≤ r ^ 5 := by
      calc
        (1 : ℝ) = 1 ^ 5 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h 5
    rw [hr5] at hp
    norm_num [q] at hp
  -- t₂ = r * X(r) / X(q^5)
  have hq5 : q ^ 5 = (1 : ℝ) / 3200000 := by norm_num [q]
  have hxpos : 0 < X r := X_pos r hr0 hr1
  have hypos : 0 < X (q ^ 5) := X_pos _ (by positivity) (by rw [hq5]; norm_num)
  have hylo : (999 : ℝ) / 1000 < X (q ^ 5) := by
    exact X_lower (q ^ 5) (by positivity) (by rw [hq5]; norm_num)
  have hxhi := X_upper3 r hr0 hr1
  rw [hr5] at hxhi
  -- r*(1-r) ≤ 1/4
  have h_r1mr : r * (1 - r) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (r - 1 / 2)]
  -- r * X(r) ≤ (1/4) * (1 - (109/200)^3) * (19/20)
  have hr3 : 0 ≤ 1 - r ^ 3 :=
    sub_nonneg.mpr (pow_lt_one₀ hr0.le hr1 (by decide : (3 : ℕ) ≠ 0)).le
  have hqsub : 0 ≤ 1 - q := sub_nonneg.mpr h1.le
  have hb : r * X r ≤ (1 / 4 : ℝ) * (1 - ((109 : ℝ) / 200) ^ 3) * (19 / 20) := by
    calc
      r * X r ≤ r * ((1 - r) * (1 - r ^ 3) * (1 - q)) :=
        mul_le_mul_of_nonneg_left hxhi hr0.le
      _ = (r * (1 - r)) * (1 - r ^ 3) * (1 - q) := by ring
      _ ≤ (1 / 4 : ℝ) * (1 - r ^ 3) * (1 - q) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h_r1mr hr3) hqsub
      _ ≤ (1 / 4 : ℝ) * (1 - ((109 : ℝ) / 200) ^ 3) * (19 / 20) := by
        have h_r3 : ((109 : ℝ) / 200) ^ 3 ≤ r ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hrlo.le 3
        have h_1mq : (1 - q : ℝ) = 19 / 20 := by norm_num [q]
        rw [h_1mq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_left h_r3 1)
            (by norm_num : (0:ℝ) ≤ 1/4))
          (by norm_num : (0:ℝ) ≤ 19/20)
  -- t₂ < 1/5
  change r * X r / X (q ^ 5) < 1/5
  apply (div_lt_iff₀ hypos).2
  calc
    r * X r ≤ (1 / 4 : ℝ) * (1 - ((109 : ℝ) / 200) ^ 3) * (19 / 20) := hb
    _ < (1/5 : ℝ) * (999/1000) := by norm_num
    _ < (1/5 : ℝ) * X (q ^ 5) :=
      mul_lt_mul_of_pos_left hylo (by norm_num)

end RNotes.PartI.Chapter02.T2ProductBounds


