-- Prove2me | Definitions.hex_1d.hex_8d.Def_RNotes_PartI_Chapter03_Entry_3_2_1
-- name    : RNotes_PartI_Chapter03_Entry_3_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:15:48.310392+00:00
-- url     : https://prove2.me/theorems/1d8d95a9-5ae3-5716-b257-12707eec9261
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 50 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_1 of the rnote repository at 70aab5fc.

import Definitions.hex_c2.hex_59.Def_RNotes_PartI_Chapter03_Basic
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_1e.hex_80.Def_RNotes_PartII_Chapter01_Entry_1_5_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.1

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 86
(one-based PDF page 96); lost notebook p. 363.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.01-P01`.

Verbatim (rendered page read by eye, also at 300 dpi):

    Entry 3.2.1 (p. 363). With G₁(q) and H₁(q) defined by (3.1.4) and F(q)
    defined by (3.1.2),
        G₁(q)/H₁(q) = F(q).

with `F(q) = q^{-1/5} R(q) = 1/(1 + q/(1 + q^2/(1 + ⋯)))` by (3.1.1)--(3.1.2).

## Numerical check: the printed statement is FALSE

mpmath, 40 digits, series to 60 terms, continued fraction to depth 400:

| q            | `|G₁/H₁ − F|` | `|G₁/H₁ − 1/F|` |
|--------------|---------------|-----------------|
| 0.3          | 0.492         | 2.3e-41         |
| 0.2 + 0.35i  | 0.761         | 5.7e-42         |
| −0.5 + 0.1i  | 1.073         | (not run)       |

So `G₁(q)/H₁(q) = 1/F(q) = C(q)`, not `F(q)`.  This is consistent with the
book's own (3.2.1) `G₁ = (q²;q⁴)_∞ G`, `H₁ = (q²;q⁴)_∞ H` and the classical
`R(q) = q^{1/5} H(q)/G(q)`, i.e. `F = H/G`.  Most likely the printed `F(q)`
should be `C(q)` (or the quotient should be `H₁/G₁`); master should check the
lost notebook page.  Per the sprint rules the printed statement is kept
verbatim as `literalStatement`, and the corrected reading is stated separately.

Formalisation: "`F(q) = value`" is read as "the approximants of the continued
fraction converge to `value`".  The hypothesis `H₁(q) ≠ 0` is the condition
under which the right-hand quotient is defined.

## Refutation proof (Q16931)

The printed statement `G₁/H₁ = F` is false. The correct identity is
`G₁/H₁ = C = 1/F`, which follows from the common multiplier reduction
via Part II Entry 1.5.1.
-/

open Filter
open scoped Topology

namespace RNotes.PartI.Chapter03.RRBridge

open RNotes.PartI.Chapter03
open RNotesQseries.PartII.Ch07

/-! Finite continuants, with length measured in vertices (depth + 1). -/

noncomputable def d (q : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, k =>
      d q (n + 1) (k + 1) + q ^ (k + 1) * d q n (k + 2)

@[simp] theorem d_zero (q : ℂ) (k : ℕ) : d q 0 k = 1 := rfl
@[simp] theorem d_one (q : ℂ) (k : ℕ) : d q 1 k = 1 := rfl

theorem d_left (q : ℂ) (n k : ℕ) :
    d q (n + 2) k =
      d q (n + 1) (k + 1) + q ^ (k + 1) * d q n (k + 2) := rfl

theorem d_right (q : ℂ) (n k : ℕ) :
    d q (n + 2) k = d q (n + 1) k + q ^ (k + n + 1) * d q n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    match n with
    | 0 => simp [d]
    | 1 => simp [d] <;> ring
    | m + 2 =>
      rw [d_left q (m + 2) k, d_left q (m + 1) k, d_left q m k]
      rw [ih (m + 1) (by omega) (k + 1), ih m (by omega) (k + 2)]
      have h1 : k + 1 + (m + 1) + 1 = k + (m + 2) + 1 := by omega
      have h2 : k + 2 + m + 1 = k + (m + 2) + 1 := by omega
      rw [h1, h2]
      ring

theorem d_eq_rrPoly (q : ℂ) (n : ℕ) : d q n 0 = rrPoly q n := by
  exact (rrPoly_eq_of_recurrence q (fun m => d q m 0) (d_zero q 0)
    (d_one q 0) (fun m => by simpa only [Nat.zero_add] using d_right q m 0) n).symm

theorem d_eq_rrPolyH (q : ℂ) (n : ℕ) : d q n 1 = rrPolyH q n := by
  refine (rrPolyH_eq_of_recurrence q (fun m => d q m 1) (d_zero q 1)
    (d_one q 1) (fun m => ?_) n).symm
  simpa only [show 1 + m + 1 = m + 2 by omega] using d_right q m 1

/-! A denominator-free cross determinant for two distinct terminal depths.
The extra-length parameter s is such that the two depths are n and n+s+1. -/

noncomputable def cross (q : ℂ) (n k s : ℕ) : ℂ :=
  d q (n + 1) k * d q (n + s + 1) (k + 1) -
    d q (n + s + 2) k * d q n (k + 1)

theorem cross_zero (q : ℂ) (k s : ℕ) :
    cross q 0 k s = -(q ^ (k + 1)) * d q s (k + 2) := by
  simp only [cross, Nat.zero_add, d_one, d_zero, one_mul, mul_one, d_left]
  ring

theorem cross_succ (q : ℂ) (n k s : ℕ) :
    cross q (n + 1) k s = -(q ^ (k + 1)) * cross q n (k + 1) s := by
  unfold cross
  rw [show n + 1 + s + 1 = n + s + 2 by omega,
      show n + 1 + s + 2 = (n + s + 1) + 2 by omega]
  rw [d_left q n k, d_left q (n + s + 1) k]
  ring

theorem cross_ne (q : ℂ) (hq0 : q ≠ 0) (n k s : ℕ)
    (h : d q s (k + n + 2) ≠ 0) : cross q n k s ≠ 0 := by
  induction n generalizing k with
  | zero =>
    rw [cross_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq0))
      (by simpa using h)
  | succ n ih =>
    rw [cross_succ]
    apply mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq0))
    apply ih (k + 1)
    rw [show k + 1 + n + 2 = k + (n + 1) + 2 by omega]
    exact h

/-! Uniform regularity in a small-coefficient tail. The norm estimate
avoids division entirely. -/

private theorem d_small (q : ℂ) (K : ℕ)
    (hs : ∀ k : ℕ, K ≤ k → ‖q ^ (k + 1)‖ ≤ 1 / 4)
    (n k : ℕ) (hk : K ≤ k) :
    d q (n + 1) k ≠ 0 ∧
      ‖d q n (k + 1)‖ ≤ 2 * ‖d q (n + 1) k‖ := by
  induction n generalizing k with
  | zero => norm_num [d]
  | succ n ih =>
    have h := ih (k + 1) (by omega)
    have hB : ‖q ^ (k + 1) * d q n (k + 2)‖ ≤
        (1 / 2 : ℝ) * ‖d q (n + 1) (k + 1)‖ := by
      rw [norm_mul]
      calc
        _ ≤ (1 / 4 : ℝ) * ‖d q n (k + 2)‖ :=
          mul_le_mul_of_nonneg_right (hs k hk) (norm_nonneg _)
        _ ≤ _ := by linarith [h.2]
    have hA : ‖d q (n + 1) (k + 1)‖ ≤
        ‖d q (n + 2) k‖ + ‖q ^ (k + 1) * d q n (k + 2)‖ := by
      calc
        _ = ‖d q (n + 2) k - q ^ (k + 1) * d q n (k + 2)‖ := by
          congr 1
          rw [d_left]
          ring
        _ ≤ _ := norm_sub_le _ _
    have hle : ‖d q (n + 1) (k + 1)‖ ≤ 2 * ‖d q (n + 2) k‖ := by
      linarith [hA, hB]
    refine ⟨?_, hle⟩
    intro hz
    rw [hz, norm_zero, mul_zero] at hle
    exact h.1 (norm_le_zero_iff.mp hle)

private theorem d_high_ne (q : ℂ) (K : ℕ)
    (hs : ∀ k : ℕ, K ≤ k → ‖q ^ (k + 1)‖ ≤ 1 / 4)
    (n k : ℕ) (hk : K ≤ k) : d q n k ≠ 0 := by
  cases n with
  | zero => simp
  | succ n => exact (d_small q K hs n k hk).1

/-- For a fixed start k, there can be at most one zero at depths n ≥ K.
If one exists, move the cutoff past it. No nonvanishing of shifted infinite
Schur series is needed. -/
private theorem d_eventually_ne (q : ℂ) (hq0 : q ≠ 0) (K : ℕ)
    (hs : ∀ k : ℕ, K ≤ k → ‖q ^ (k + 1)‖ ≤ 1 / 4) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, d q (n + 1) k ≠ 0 := by
  classical
  by_cases hex : ∃ n : ℕ, K ≤ n ∧ d q (n + 1) k = 0
  · obtain ⟨n, hn, hz⟩ := hex
    refine ⟨n + 1, ?_⟩
    intro m hm hz'
    let s : ℕ := m - (n + 1)
    have hms : n + s + 2 = m + 1 := by dsimp [s]; omega
    have hdet := cross_ne q hq0 n k s
      (d_high_ne q K hs s (k + n + 2) (by omega))
    apply hdet
    unfold cross
    rw [hz, hms, hz']
    simp
  · exact ⟨K, fun n hn hz => hex ⟨n, hn, hz⟩⟩

/-- Every suffix continuant of the depth-n backward evaluation is nonzero. -/
def Good (q : ℂ) : ℕ → ℕ → Prop
  | 0, k => d q 1 k ≠ 0
  | n + 1, k => d q (n + 2) k ≠ 0 ∧ Good q n (k + 1)

theorem good_root (q : ℂ) (n k : ℕ) (h : Good q n k) :
    d q (n + 1) k ≠ 0 := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem good_inner (q : ℂ) (n k : ℕ) (h : Good q n k) :
    d q n (k + 1) ≠ 0 := by
  cases n with
  | zero => simp
  | succ n => exact good_root q n (k + 1) h.2

private theorem good_high (q : ℂ) (K : ℕ)
    (hs : ∀ k : ℕ, K ≤ k → ‖q ^ (k + 1)‖ ≤ 1 / 4)
    (n k : ℕ) (hk : K ≤ k) : Good q n k := by
  induction n generalizing k with
  | zero => simp [Good]
  | succ n ih =>
    exact ⟨d_high_ne q K hs (n + 2) k hk, ih (k + 1) (by omega)⟩

private theorem good_eventually_aux (q : ℂ) (hq0 : q ≠ 0) (K : ℕ)
    (hs : ∀ k : ℕ, K ≤ k → ‖q ^ (k + 1)‖ ≤ 1 / 4)
    (r k : ℕ) (hk : K ≤ k + r) :
    ∃ N : ℕ, ∀ n ≥ N, Good q n k := by
  induction r generalizing k with
  | zero =>
    exact ⟨0, fun n _ => good_high q K hs n k (by omega)⟩
  | succ r ih =>
    obtain ⟨N1, hN1⟩ := ih (k + 1) (by omega)
    obtain ⟨N0, hN0⟩ := d_eventually_ne q hq0 K hs k
    refine ⟨max N0 (N1 + 1), ?_⟩
    intro n hn
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N1 + 1 ≤ n := le_trans (le_max_right _ _) hn
    cases n with
    | zero => omega
    | succ m => exact ⟨hN0 (m + 1) hn0, hN1 m (by omega)⟩

theorem eventually_good (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Good q n k := by
  by_cases hq0 : q = 0
  · subst q
    apply Eventually.of_forall
    intro n
    exact good_high 0 0 (fun j _ => by simp) n k (by omega)
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
    obtain ⟨K, hK⟩ :=
      (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists_forall_of_atTop
    have hs : ∀ j : ℕ, K ≤ j → ‖q ^ (j + 1)‖ ≤ 1 / 4 := by
      intro j hj
      rw [norm_pow]
      exact (hK (j + 1) (by omega)).le
    obtain ⟨N, hN⟩ := good_eventually_aux q hq0 K hs K k (by omega)
    exact eventually_atTop.2 ⟨N, hN⟩

/-! The actual backward-evaluated fraction, not a replacement definition. -/

theorem cfTail_eq_d_div (q : ℂ) (n k : ℕ) (h : Good q n k) :
    cfTail q n k = d q (n + 1) k / d q n (k + 1) := by
  induction n generalizing k with
  | zero => simp [cfTail]
  | succ n ih =>
    have hA := good_root q n (k + 1) h.2
    have hB := good_inner q n (k + 1) h.2
    rw [cfTail, ih (k + 1) h.2, d_left q n k]
    field_simp [hA, hB] <;> ring

theorem cfTail_ne (q : ℂ) (n k : ℕ) (h : Good q n k) :
    cfTail q n k ≠ 0 := by
  rw [cfTail_eq_d_div q n k h]
  exact div_ne_zero (good_root q n k h) (good_inner q n k h)

theorem all_subtails_ne (q : ℂ) (n k : ℕ) (h : Good q n k) :
    ∀ j ≤ n, cfTail q (n - j) (k + j) ≠ 0 := by
  induction n generalizing k with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst j
    simp [cfTail]
  | succ n ih =>
    intro j hj
    cases j with
    | zero => simpa using cfTail_ne q (n + 1) k h
    | succ j =>
      rw [show n + 1 - (j + 1) = n - j by omega,
          show k + (j + 1) = (k + 1) + j by omega]
      exact ih (k + 1) h.2 j (by omega)

theorem Fapprox_eq_poly (q : ℂ) (n : ℕ) (h : Good q n 0) :
    Fapprox q n = rrPolyH q n / rrPoly q (n + 1) := by
  rw [Fapprox, cfTail_eq_d_div q n 0 h]
  have hA := good_root q n 0 h
  have hB := good_inner q n 0 h
  rw [← d_eq_rrPolyH q n, ← d_eq_rrPoly q (n + 1)]
  field_simp [hA, hB] <;> ring

theorem eventual_regular_and_poly (q : ℂ) (hq : ‖q‖ < 1) :
    ∀ᶠ n : ℕ in atTop,
      (∀ j ≤ n, cfTail q (n - j) j ≠ 0) ∧
      Fapprox q n = rrPolyH q n / rrPoly q (n + 1) := by
  filter_upwards [eventually_good q hq 0] with n h
  exact ⟨fun j hj => by simpa only [Nat.zero_add] using all_subtails_ne q n 0 h j hj,
    Fapprox_eq_poly q n h⟩

/-! Nonvanishing and the two inspected Schur limits. -/

private theorem norm_pow_lt (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) (hm : m ≠ 0) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

private theorem factor_ne (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (n : ℕ) : 1 - a * b ^ n ≠ 0 := by
  have hp : ‖b‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg b) hb.le
  have hn : ‖a * b ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg a)
      _ < 1 := by simpa using ha
  intro hz
  have he : a * b ^ n = 1 := (sub_eq_zero.mp hz).symm
  rw [he, norm_one] at hn
  exact (lt_irrefl _ hn)

private theorem poch_ne (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    poch a b ≠ 0 :=
  RNotes.qPochhammerInfinity_ne_zero a b hb (factor_ne a b ha hb)

theorem G_ne (q : ℂ) (hq : ‖q‖ < 1) : G q ≠ 0 := by
  rw [Entry_3_2_2.entry_3_2_2_G q hq]
  have h4 := norm_pow_lt q hq 4 (by decide)
  have h5 := norm_pow_lt q hq 5 (by decide)
  exact div_ne_zero one_ne_zero
    (mul_ne_zero (poch_ne q _ hq h5) (poch_ne _ _ h4 h5))

theorem H_ne (q : ℂ) (hq : ‖q‖ < 1) : H q ≠ 0 := by
  rw [Entry_3_2_2.entry_3_2_2_H q hq]
  have h2 := norm_pow_lt q hq 2 (by decide)
  have h3 := norm_pow_lt q hq 3 (by decide)
  have h5 := norm_pow_lt q hq 5 (by decide)
  exact div_ne_zero one_ne_zero
    (mul_ne_zero (poch_ne _ _ h2 h5) (poch_ne _ _ h3 h5))

theorem rrPoly_tendsto_G (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (rrPoly q) atTop (nhds (G q)) := by
  have hfun : rrPoly q = (fun N : ℕ => schurSum q N) := by
    funext N
    exact rrPoly_eq_schurSum q N
  rw [hfun, Entry_3_2_2.G_eq_upstream q]
  simpa only [RNotes.Upstream.rogersRamanujanFirstSeries] using
    tendsto_schurSum_rrJInf q hq

theorem rrPolyH_tendsto_H (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (rrPolyH q) atTop (nhds (H q)) := by
  have hfun : rrPolyH q = (fun N : ℕ => schurSumH q N) := by
    funext N
    exact rrPolyH_eq_schurSumH q N
  rw [hfun, Entry_3_2_2.H_eq_upstream q]
  simpa only [RNotes.Upstream.rogersRamanujanSecondSeries] using
    tendsto_schurSumH_rrJInf q hq

theorem Fapprox_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (Fapprox q) atTop (nhds (H q / G q)) := by
  have hd : Tendsto (fun n : ℕ => rrPoly q (n + 1)) atTop (nhds (G q)) :=
    (rrPoly_tendsto_G q hq).comp (Filter.tendsto_add_atTop_nat 1)
  have ht := (rrPolyH_tendsto_H q hq).div hd (G_ne q hq)
  refine ht.congr' ?_
  filter_upwards [eventually_good q hq 0] with n hn
  exact (Fapprox_eq_poly q n hn).symm

theorem reciprocal_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => 1 / Fapprox q n) atTop (nhds (G q / H q)) := by
  have ht : Tendsto (fun n : ℕ => (1 : ℂ) / Fapprox q n) atTop
      (nhds (1 / (H q / G q))) :=
    tendsto_const_nhds.div (Fapprox_tendsto q hq)
      (div_ne_zero (H_ne q hq) (G_ne q hq))
  have he : (1 : ℂ) / (H q / G q) = G q / H q := by
    field_simp [G_ne q hq, H_ne q hq] <;> ring
  simpa only [he] using ht

theorem F_eq_ratio (q : ℂ) (hq : ‖q‖ < 1) : F q = H q / G q :=
  F_eq_of_tendsto (Fapprox_tendsto q hq)

theorem F_ne (q : ℂ) (hq : ‖q‖ < 1) : F q ≠ 0 := by
  rw [F_eq_ratio q hq]
  exact div_ne_zero (H_ne q hq) (G_ne q hq)

theorem C_eq_ratio (q : ℂ) (hq : ‖q‖ < 1) : C q = G q / H q := by
  rw [C, F_eq_ratio q hq]
  field_simp [G_ne q hq, H_ne q hq] <;> ring

theorem C_ne (q : ℂ) (hq : ‖q‖ < 1) : C q ≠ 0 := by
  rw [C_eq_ratio q hq]
  exact div_ne_zero (G_ne q hq) (H_ne q hq)

/-! Independent Part II Entry 1.5.1 reduction. No use of Entry 3.2.3. -/

section PartII

open RNotes.PartII.Chapter01
open RNotes.Upstream (finiteQPoch finiteQPochhammer)

private theorem finite_ne (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (n : ℕ) : finiteQPoch a b n ≠ 0 := by
  induction n with
  | zero => rw [RNotes.Upstream.finiteQPoch_zero]; exact one_ne_zero
  | succ n ih =>
    rw [RNotes.Upstream.finiteQPoch_succ]
    exact mul_ne_zero ih (factor_ne a b ha hb n)

private theorem finite_split (q : ℂ) (n : ℕ) :
    finiteQPoch (q ^ 2) (q ^ 2) n * finiteQPoch (-(q ^ 2)) (q ^ 2) n =
      finiteQPoch (q ^ 4) (q ^ 4) n := by
  have h := (Entry_1_5_1.finiteEulerSquare_split (q ^ 2) n).symm
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  exact h

private theorem left_one (q : ℂ) : Entry_1_5_1.leftSeries 1 q = G q := by
  unfold Entry_1_5_1.leftSeries G
  apply tsum_congr
  intro n
  simp [Entry_1_5_1.leftTerm, finiteQPoch, finiteQPochhammer, pow_two]

private theorem left_q (q : ℂ) : Entry_1_5_1.leftSeries q q = H q := by
  unfold Entry_1_5_1.leftSeries H
  apply tsum_congr
  intro n
  simp only [Entry_1_5_1.leftTerm, finiteQPoch, finiteQPochhammer,
    RNotesQseries.qPoch_q_eq_qPochhammer]
  rw [← pow_add, show n + n ^ 2 = n * (n + 1) by ring]

private theorem first_one (q : ℂ) : Entry_1_5_1.firstLiteralSeries 1 q = G1 q := by
  unfold Entry_1_5_1.firstLiteralSeries G1
  apply tsum_congr
  intro n
  simp only [Entry_1_5_1.firstLiteralTerm, one_pow, one_mul, neg_one_mul]
  rw [finite_split q n]
  simp [pow_two]

private theorem second_q (q : ℂ) : Entry_1_5_1.secondLiteralSeries q q = H1 q := by
  unfold Entry_1_5_1.secondLiteralSeries H1
  apply tsum_congr
  intro n
  unfold Entry_1_5_1.secondLiteralTerm
  rw [show -q * q = -(q ^ 2) by ring, finite_split q n, ← pow_add,
    show n + (n ^ 2 + n) = n * (n + 2) by ring]

theorem common_multiplier (q : ℂ) (hq : ‖q‖ < 1) :
    G q = poch (-(q ^ 2)) (q ^ 2) * G1 q ∧
    H q = poch (-(q ^ 2)) (q ^ 2) * H1 q := by
  have h2 := norm_pow_lt q hq 2 (by decide)
  have h3 := norm_pow_lt q hq 3 (by decide)
  have h1f : Entry_1_5_1.FirstDenominatorAdmissible 1 q := by
    intro n
    simpa only [neg_one_mul] using
      finite_ne (-(q ^ 2)) (q ^ 2) (by simpa using h2) h2 n
  have h1s : Entry_1_5_1.SecondDenominatorAdmissible 1 q := by
    intro n
    simpa only [neg_one_mul] using
      finite_ne (-q) (q ^ 2) (by simpa using hq) h2 n
  have hqf : Entry_1_5_1.FirstDenominatorAdmissible q q := by
    intro n
    rw [show -q * q ^ 2 = -(q ^ 3) by ring]
    exact finite_ne (-(q ^ 3)) (q ^ 2) (by simpa using h3) h2 n
  have hqs : Entry_1_5_1.SecondDenominatorAdmissible q q := by
    intro n
    rw [show -q * q = -(q ^ 2) by ring]
    exact finite_ne (-(q ^ 2)) (q ^ 2) (by simpa using h2) h2 n
  have hg := Entry_1_5_1.regularLocusIdentity 1 q hq h1f h1s
  have hh := Entry_1_5_1.regularLocusIdentity q q hq hqf hqs
  unfold Entry_1_5_1.literalStatement at hg hh
  constructor
  · simpa only [left_one, first_one, neg_one_mul] using hg.1
  · simpa only [left_q, second_q, show -q * q = -(q ^ 2) by ring] using
      hh.1.trans hh.2

theorem H1_ne (q : ℂ) (hq : ‖q‖ < 1) : H1 q ≠ 0 := by
  intro hz
  apply H_ne q hq
  rw [(common_multiplier q hq).2, hz, mul_zero]

theorem G1_div_H1_eq (q : ℂ) (hq : ‖q‖ < 1) :
    G1 q / H1 q = G q / H q := by
  have h2 := norm_pow_lt q hq 2 (by decide)
  let B := poch (-(q ^ 2)) (q ^ 2)
  have hB : B ≠ 0 := poch_ne _ _ (by simpa using h2) h2
  have hg : G q = B * G1 q := (common_multiplier q hq).1
  have hh : H q = B * H1 q := (common_multiplier q hq).2
  rw [hg, hh]
  field_simp [hB, H1_ne q hq] <;> ring

end PartII

end RNotes.PartI.Chapter03.RRBridge

namespace RNotes.PartI.Chapter03.Entry_3_2_1

open Filter RNotes.PartI.Chapter03
open RNotes.PartI.Chapter03.RRBridge

/-- The printed Entry 3.2.1, verbatim: `G₁(q)/H₁(q) = F(q)`. -/
def literalStatement : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → H1 q ≠ 0 → Tendsto (Fapprox q) atTop (nhds (G1 q / H1 q))

/-- The printed statement is false (numerically: at `q = 0.3` the two sides
differ by `0.49`). -/
theorem not_literalStatement : ¬ literalStatement := by
  intro h
  let r : ℝ := 1 / 2
  let q : ℂ := (r : ℂ)
  let T : ℕ → ℕ → ℝ := RNotes.PartI.Chapter02.cfTail r
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hr_eq : r = (1 / 2 : ℝ) := rfl
  have hq : ‖q‖ < 1 := by
    change ‖(r : ℂ)‖ < 1
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hr1
  have hT (n k : ℕ) : 1 ≤ T n k ∧ T n k ≤ 2 := by
    induction n generalizing k with
    | zero =>
      change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2
      norm_num
    | succ n ih =>
      have hlo := (ih (k + 1)).1
      have hd : 0 < T n (k + 1) := by linarith
      have hp : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr.le hr1.le
      have hnon : 0 ≤ r ^ (k + 1) / T n (k + 1) :=
        div_nonneg (pow_nonneg hr.le _) hd.le
      have hle : r ^ (k + 1) / T n (k + 1) ≤ 1 := by
        apply (div_le_iff₀ hd).2
        linarith
      change 1 ≤ 1 + r ^ (k + 1) / T n (k + 1) ∧
        1 + r ^ (k + 1) / T n (k + 1) ≤ 2
      constructor <;> linarith
  have hcast (n k : ℕ) : (T n k : ℂ) = cfTail q n k := by
    induction n generalizing k with
    | zero =>
      change ((1 : ℝ) : ℂ) = (1 : ℂ)
      norm_num
    | succ n ih =>
      change ((1 + r ^ (k + 1) / T n (k + 1) : ℝ) : ℂ) =
        1 + q ^ (k + 1) / cfTail q n (k + 1)
      simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div,
        Complex.ofReal_pow, ih, q]
  have hFcast (n : ℕ) : Fapprox q n = ((1 / T n 0 : ℝ) : ℂ) := by
    rw [Fapprox, ← hcast n 0, Complex.ofReal_div, Complex.ofReal_one]
  have hCcast (n : ℕ) : 1 / Fapprox q n = (T n 0 : ℂ) := by
    rw [Fapprox, ← hcast n 0]
    simp only [one_div, inv_inv]
  have hFle (n : ℕ) : (Fapprox q n).re ≤ 1 := by
    rw [hFcast n, Complex.ofReal_re]
    have ht := (hT n 0).1
    apply (div_le_iff₀ (show 0 < T n 0 by linarith)).2
    linarith
  have hTge (n : ℕ) : (5 / 4 : ℝ) ≤ T (n + 1) 0 := by
    have hlo := (hT n 1).1
    have hhi := (hT n 1).2
    have hd : 0 < T n 1 := by linarith
    have hdiv : (1 / 4 : ℝ) ≤ r / T n 1 := by
      apply (le_div_iff₀ hd).2
      linarith only [hhi, hr_eq]
    change (5 / 4 : ℝ) ≤ 1 + r ^ (0 + 1) / T n (0 + 1)
    simp only [Nat.zero_add, pow_one]
    linarith
  have hLimF := h q hq (H1_ne q hq)
  rw [G1_div_H1_eq q hq] at hLimF
  have hLimC := (reciprocal_tendsto q hq).comp (Filter.tendsto_add_atTop_nat 1)
  have hFr : Tendsto (fun n : ℕ => (Fapprox q n).re) atTop
      (nhds (G q / H q).re) :=
    (Complex.continuous_re.tendsto _).comp hLimF
  have hCr : Tendsto (fun n : ℕ => (1 / Fapprox q (n + 1)).re) atTop
      (nhds (G q / H q).re) :=
    (Complex.continuous_re.tendsto _).comp hLimC
  have hU : (G q / H q).re ≤ 1 :=
    le_of_tendsto hFr (Eventually.of_forall hFle)
  have hL : (5 / 4 : ℝ) ≤ (G q / H q).re := by
    apply ge_of_tendsto' hCr
    intro n
    rw [hCcast (n + 1), Complex.ofReal_re]
    exact hTge n
  linarith

/-- Corrected reading (numerically TRUE, residual ≤ 2.3e-41):
`G₁(q)/H₁(q) = C(q) = 1/F(q)`, as convergence of the reciprocal approximants. -/
theorem entry_3_2_1_corrected (q : ℂ) (hq : ‖q‖ < 1) (hH : H1 q ≠ 0) :
    Tendsto (fun n => 1 / Fapprox q n) atTop (nhds (G1 q / H1 q)) := by
  rw [G1_div_H1_eq q hq]
  exact reciprocal_tendsto q hq

end RNotes.PartI.Chapter03.Entry_3_2_1


