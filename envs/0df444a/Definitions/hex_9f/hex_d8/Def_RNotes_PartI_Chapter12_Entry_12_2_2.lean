-- Prove2me | Definitions.hex_9f.hex_d8.Def_RNotes_PartI_Chapter12_Entry_12_2_2
-- name    : RNotes_PartI_Chapter12_Entry_12_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:01:00.939103+00:00
-- url     : https://prove2.me/theorems/9fd8c8f1-b0b3-5743-909b-19860d3dbb03
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_2_2
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 72 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_2_2 of the rnote repository at 163a232e.

import Mathlib.Analysis.Normed.Group.Tannery
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.2.2

Andrews--Berndt, Part I, Entry 12.2.2, printed page 264, records the
reciprocal-theta partial fraction

```text
  sum n in Z, (-1)^n q^(n(n+1)/2) / (1-c*q^n)
    = (q;q)_infinity^2 / ((c;q)_infinity (q/c;q)_infinity).
```

The ordinary bilateral expression requires `q != 0`.  The product parameter
`q/c` additionally requires `c != 0`, and `c` must avoid every integral
power of `q`; these hypotheses also exclude every Lambert denominator.
-/

namespace RNotes.PartI.Chapter12.Entry_12_2_2

open RNotes
open Filter
open scoped BigOperators Topology

def OrbitAvoid (q c : ℂ) : Prop :=
  ∀ k : ℤ, c ≠ q ^ k

def Domain (q c : ℂ) : Prop :=
  ‖q‖ < 1 ∧ q ≠ 0 ∧ c ≠ 0 ∧ OrbitAvoid q c

noncomputable def term (q c : ℂ) (j : ℤ) : ℂ :=
  (-1 : ℂ) ^ j * q ^ thetaForwardExponent j /
    (1 - c * q ^ j)

noncomputable def series (q c : ℂ) : ℂ :=
  ∑' j : ℤ, term q c j

noncomputable def positiveTerm (q c : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n /
    (1 - c * q ^ n)

noncomputable def negativeTerm (q c : ℂ) (m : ℕ) : ℂ :=
  -((-1 : ℂ) ^ (m + 1) *
    q ^ RNotesQseries.triangular (m + 1) / (c - q ^ (m + 1)))

theorem orbitAvoid_one (h : OrbitAvoid q c) : c ≠ 1 := by
  simpa using h 0

theorem one_sub_c_mul_zpow_ne_zero
    (hq0 : q ≠ 0) (horbit : OrbitAvoid q c) (j : ℤ) :
    1 - c * q ^ j ≠ 0 := by
  apply sub_ne_zero.mpr
  intro heq
  apply horbit (-j)
  have hqj : q ^ j ≠ 0 := zpow_ne_zero _ hq0
  apply (mul_right_cancel₀ hqj)
  calc
    c * q ^ j = 1 := heq.symm
    _ = q ^ (-j) * q ^ j := by
      rw [zpow_neg, inv_mul_cancel₀ hqj]

theorem c_sub_pow_ne_zero
    (horbit : OrbitAvoid q c) (n : ℕ) :
    c - q ^ n ≠ 0 := by
  apply sub_ne_zero.mpr
  simpa using horbit (n : ℤ)

theorem term_natCast (q c : ℂ) (n : ℕ) :
    term q c (n : ℤ) = positiveTerm q c n := by
  unfold term positiveTerm
  simp only [zpow_natCast, thetaForwardExponent_natCast]
  rw [show n * (n + 1) / 2 = RNotesQseries.triangular n by
    rfl]

theorem term_negSucc (q c : ℂ) (hq0 : q ≠ 0) (m : ℕ) :
    term q c (Int.negSucc m) = negativeTerm q c m := by
  have hqk : q ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hq0
  rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega]
  unfold term negativeTerm
  rw [thetaForwardExponent_neg_natCast]
  simp only [zpow_neg, zpow_natCast]
  have hsign : ((-1 : ℂ) ^ (m + 1))⁻¹ = (-1 : ℂ) ^ (m + 1) := by
    rw [← inv_pow]
    norm_num
  rw [hsign]
  field_simp [hqk]
  rw [← pow_add]
  have hexponent :
      (m + 1) * (m + 1 - 1) / 2 + (m + 1) =
        RNotesQseries.triangular (m + 1) := by
    calc
      (m + 1) * (m + 1 - 1) / 2 + (m + 1) =
          Nat.choose (m + 1) 2 + (m + 1) := by
        rw [Nat.choose_two_right]
      _ = RNotesQseries.triangular (m + 1) :=
        (RNotes.forward_triangular_eq_choose_add (m + 1)).symm
  rw [hexponent]
  rw [show c - q ^ (m + 1) = -(q ^ (m + 1) - c) by ring, div_neg]
  ring

private theorem exists_one_sub_pow_inv_norm_bound
    (c q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(1 - c * q ^ n)⁻¹‖ ≤ C := by
  have hpow : Tendsto (fun n : ℕ => c * q ^ n) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul c
  have hden : Tendsto (fun n : ℕ => 1 - c * q ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have hinv : Tendsto (fun n : ℕ => (1 - c * q ^ n)⁻¹)
      atTop (𝓝 (1 : ℂ)) := by
    simpa using hden.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hinv).exists_norm_le
  have hC0 : 0 ≤ C :=
    (norm_nonneg ((1 - c * q ^ 0)⁻¹)).trans (hC _ ⟨0, rfl⟩)
  exact ⟨C, hC0, fun n => hC _ ⟨n, rfl⟩⟩

private theorem exists_c_sub_succ_pow_inv_norm_bound
    (c q : ℂ) (hq : ‖q‖ < 1) (hc0 : c ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(c - q ^ (n + 1))⁻¹‖ ≤ C := by
  have hpow : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const q
  have hden : Tendsto (fun n : ℕ => c - q ^ (n + 1)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub hpow
  have hinv : Tendsto (fun n : ℕ => (c - q ^ (n + 1))⁻¹)
      atTop (𝓝 c⁻¹) := by
    simpa using hden.inv₀ hc0
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hinv).exists_norm_le
  have hC0 : 0 ≤ C :=
    (norm_nonneg ((c - q ^ (0 + 1))⁻¹)).trans (hC _ ⟨0, rfl⟩)
  exact ⟨C, hC0, fun n => hC _ ⟨n, rfl⟩⟩

theorem triangularPower_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ RNotesQseries.triangular n) := by
  have hs := summable_thetaNatTerm q q hq
  apply hs.congr
  intro n
  unfold thetaNatTerm
  rw [← pow_add]
  congr 2
  rw [RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add]
  omega

theorem positiveTerm_summable (q c : ℂ) (hq : ‖q‖ < 1) :
    Summable (positiveTerm q c) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_one_sub_pow_inv_norm_bound c q hq
  have hmajor : Summable (fun n : ℕ =>
      C * ‖q ^ RNotesQseries.triangular n‖) :=
    (triangularPower_summable q hq).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [positiveTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    (mul_le_mul_of_nonneg_left (hC n)
      (norm_nonneg (q ^ RNotesQseries.triangular n)))

theorem negativeTerm_summable (q c : ℂ) (hq : ‖q‖ < 1)
    (hc0 : c ≠ 0) :
    Summable (negativeTerm q c) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_c_sub_succ_pow_inv_norm_bound c q hq hc0
  have htriTail : Summable (fun m : ℕ =>
      q ^ RNotesQseries.triangular (m + 1)) :=
    (summable_nat_add_iff 1).2 (triangularPower_summable q hq)
  have hmajor : Summable (fun m : ℕ =>
      C * ‖q ^ RNotesQseries.triangular (m + 1)‖) :=
    htriTail.norm.mul_left C
  apply hmajor.of_norm_bounded
  intro m
  rw [negativeTerm, div_eq_mul_inv, norm_neg, norm_mul, norm_mul, norm_pow]
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    (mul_le_mul_of_nonneg_left (hC m)
      (norm_nonneg (q ^ RNotesQseries.triangular (m + 1))))

theorem term_summable (q c : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hc0 : c ≠ 0) :
    Summable (term q c) := by
  have hpos := positiveTerm_summable q c hq
  have hneg := negativeTerm_summable q c hq hc0
  have hrec : Summable (Int.rec (motive := fun _ => ℂ)
      (positiveTerm q c) (negativeTerm q c)) := hpos.int_rec hneg
  apply hrec.congr
  intro j
  cases j with
  | ofNat n => exact (term_natCast q c n).symm
  | negSucc m => exact (term_negSucc q c hq0 m).symm

theorem series_eq_halves (q c : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hc0 : c ≠ 0) :
    series q c =
      (∑' n : ℕ, positiveTerm q c n) +
        ∑' m : ℕ, negativeTerm q c m := by
  have hpos := positiveTerm_summable q c hq
  have hneg := negativeTerm_summable q c hq hc0
  have hterms : term q c = Int.rec (motive := fun _ => ℂ)
      (positiveTerm q c) (negativeTerm q c) := by
    funext j
    cases j with
    | ofNat n => exact term_natCast q c n
    | negSucc m => exact term_negSucc q c hq0 m
  unfold series
  rw [hterms, tsum_int_rec hpos hneg]

/-! ## The finite source precursor at `c = -1` -/

noncomputable def eulerFinite (q : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch q q N

noncomputable def minusFinite (q : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q N

noncomputable def finiteCoeff (q : ℂ) (N n : ℕ) : ℂ :=
  eulerFinite q N /
    (eulerFinite q (N - n) * eulerFinite q (N + n))

noncomputable def finitePositiveTerm (q : ℂ) (N n : ℕ) : ℂ :=
  finiteCoeff q N n *
    ((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n /
      (1 + q ^ n))

noncomputable def finiteBase (q : ℂ) (N : ℕ) : ℂ :=
  1 / (2 * eulerFinite q N) +
    2 * (∑ k ∈ Finset.range N, finitePositiveTerm q N (k + 1))

noncomputable def residualTerm (q : ℂ) (N n : ℕ) : ℂ :=
  finiteCoeff q N n *
    ((-1 : ℂ) ^ n * q ^ Nat.choose n 2 * (1 + q ^ n))

noncomputable def gosperTerm (q : ℂ) (N n : ℕ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) * eulerFinite q (N - 1) *
      q ^ Nat.choose n 2 /
    (eulerFinite q (N - n) * eulerFinite q (N + n - 1))

@[simp] theorem eulerFinite_zero (q : ℂ) :
    eulerFinite q 0 = 1 :=
  Upstream.finiteQPoch_zero q q

theorem eulerFinite_succ (q : ℂ) (N : ℕ) :
    eulerFinite q (N + 1) =
      eulerFinite q N * (1 - q ^ (N + 1)) := by
  unfold eulerFinite
  rw [Upstream.finiteQPoch_succ, pow_succ]
  ring

theorem minusFinite_succ (q : ℂ) (N : ℕ) :
    minusFinite q (N + 1) =
      minusFinite q N * (1 + q ^ (N + 1)) := by
  unfold minusFinite
  rw [Upstream.finiteQPoch_succ, pow_succ]
  ring

theorem eulerFinite_pred (q : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    eulerFinite q N =
      eulerFinite q (N - 1) * (1 - q ^ N) := by
  have hidx : N - 1 + 1 = N := by omega
  simpa only [hidx] using eulerFinite_succ q (N - 1)

theorem minusFinite_pred (q : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    minusFinite q N =
      minusFinite q (N - 1) * (1 + q ^ N) := by
  have hidx : N - 1 + 1 = N := by omega
  simpa only [hidx] using minusFinite_succ q (N - 1)

theorem eulerFinite_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    eulerFinite q N ≠ 0 :=
  finiteQPoch_ne_zero_of_norm_lt_one q q hq hq N

theorem minusFinite_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    minusFinite q N ≠ 0 :=
  finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa) hq N

theorem one_add_qpow_ne_zero (q : ℂ) (hq : ‖q‖ < 1) {N : ℕ}
    (hN : 1 ≤ N) :
    1 + q ^ N ≠ 0 := by
  intro hz
  apply minusFinite_ne_zero q hq N
  rw [minusFinite_pred q hN, hz]
  ring

theorem gosper_lower (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    gosperTerm q N 1 = 1 / eulerFinite q N := by
  unfold gosperTerm
  simp only [Nat.reduceAdd, Nat.choose, pow_zero, mul_one,
    Nat.add_sub_cancel, one_div]
  field_simp [eulerFinite_ne_zero q hq]

theorem gosper_upper (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ)
    (hN : 1 ≤ N) :
    gosperTerm q N N = -residualTerm q N N := by
  have hPN :
      eulerFinite q N =
        eulerFinite q (N - 1) * (1 - q ^ N) := by
    have hidx : N - 1 + 1 = N := by omega
    simpa only [hidx] using eulerFinite_succ q (N - 1)
  have hPtwoN :
      eulerFinite q (N + N) =
        eulerFinite q (N + N - 1) * (1 - q ^ (N + N)) := by
    have hidx : N + N - 1 + 1 = N + N := by omega
    simpa only [hidx] using eulerFinite_succ q (N + N - 1)
  unfold gosperTerm residualTerm finiteCoeff
  simp only [Nat.sub_self, eulerFinite_zero, one_mul]
  field_simp [eulerFinite_ne_zero q hq]
  rw [hPN, hPtwoN, pow_add]
  rw [pow_succ]
  ring

theorem gosper_interior (q : ℂ) (hq : ‖q‖ < 1) (N n : ℕ)
    (hn : 1 ≤ n) (hnN : n < N) :
    residualTerm q N n =
      gosperTerm q N (n + 1) - gosperTerm q N n := by
  have hPN :
      eulerFinite q N =
        eulerFinite q (N - 1) * (1 - q ^ N) := by
    have hidx : N - 1 + 1 = N := by omega
    simpa only [hidx] using eulerFinite_succ q (N - 1)
  have hleft :
      eulerFinite q (N - n) =
        eulerFinite q (N - n - 1) * (1 - q ^ (N - n)) := by
    have hidx : N - n - 1 + 1 = N - n := by omega
    simpa only [hidx] using eulerFinite_succ q (N - n - 1)
  have hright :
      eulerFinite q (N + n) =
        eulerFinite q (N + n - 1) * (1 - q ^ (N + n)) := by
    have hidx : N + n - 1 + 1 = N + n := by omega
    simpa only [hidx] using eulerFinite_succ q (N + n - 1)
  have hsplit : q ^ N = q ^ (N - n) * q ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hsub : N - (n + 1) = N - n - 1 := by omega
  have hadd : N + (n + 1) - 1 = N + n := by omega
  unfold residualTerm finiteCoeff gosperTerm
  field_simp [eulerFinite_ne_zero q hq]
  rw [hsub, hadd]
  rw [hPN, hleft, hright, RNotes.choose_two_succ]
  simp only [pow_add]
  rw [hsplit]
  ring

private theorem sum_range_telescoping (G : ℕ → ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (G (k + 1) - G k)) = G N - G 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem residual_sum (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ)
    (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N, residualTerm q N (k + 1)) =
      -1 / eulerFinite q N := by
  have hNm1 : N - 1 + 1 = N := by omega
  have hinterior :
      (∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) =
        gosperTerm q N N - gosperTerm q N 1 := by
    calc
      (∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) =
          ∑ k ∈ Finset.range (N - 1),
            (gosperTerm q N ((k + 1) + 1) -
              gosperTerm q N (k + 1)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hklt : k < N - 1 := Finset.mem_range.mp hk
        simpa using gosper_interior q hq N (k + 1) (by omega) (by omega)
      _ = gosperTerm q N N - gosperTerm q N 1 := by
        have htel :=
          sum_range_telescoping (fun j => gosperTerm q N (j + 1))
            (N - 1)
        simpa [hNm1] using htel
  have hsplit :
      (∑ k ∈ Finset.range N, residualTerm q N (k + 1)) =
        (∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) +
          residualTerm q N N := by
    have hs := Finset.sum_range_succ
      (f := fun k => residualTerm q N (k + 1)) (N - 1)
    simpa [hNm1] using hs
  rw [hsplit, hinterior, gosper_upper q hq N hN,
    gosper_lower q hq N]
  ring

theorem central_step (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ)
    (hN : 1 ≤ N) :
    (1 + q ^ N) ^ 2 * (1 / (2 * eulerFinite q N)) -
        (1 - q ^ N) * (1 / (2 * eulerFinite q (N - 1))) =
      2 * q ^ N / eulerFinite q N := by
  have hPN := eulerFinite_pred q hN
  field_simp [eulerFinite_ne_zero q hq]
  rw [hPN]
  ring

theorem finitePositiveTerm_step_top
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) (hN : 1 ≤ N) :
    (1 + q ^ N) ^ 2 * finitePositiveTerm q N N =
      q ^ N * residualTerm q N N := by
  have hplus := one_add_qpow_ne_zero q hq hN
  unfold finitePositiveTerm residualTerm
  rw [RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add, pow_add]
  field_simp [hplus]

theorem triangular_times_gap (q : ℂ) {N n : ℕ} (hnN : n ≤ N) :
    q ^ RNotesQseries.triangular n * q ^ (N - n) =
      q ^ N * q ^ Nat.choose n 2 := by
  have hsum : n + (N - n) = N := by omega
  rw [RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add, pow_add]
  calc
    (q ^ Nat.choose n 2 * q ^ n) * q ^ (N - n) =
        q ^ Nat.choose n 2 * (q ^ n * q ^ (N - n)) := by ring
    _ = q ^ Nat.choose n 2 * q ^ N := by
      rw [← pow_add, hsum]
    _ = q ^ N * q ^ Nat.choose n 2 := by ring

private theorem step_bracket (q : ℂ) {N n : ℕ} (hnN : n ≤ N) :
    (1 + q ^ N) ^ 2 -
        (1 - q ^ (N - n)) * (1 - q ^ (N + n)) =
      q ^ (N - n) * (1 + q ^ n) ^ 2 := by
  have hqN : q ^ N = q ^ (N - n) * q ^ n := by
    have hsum : N - n + n = N := by omega
    rw [← pow_add, hsum]
  have hqNp : q ^ (N + n) = q ^ N * q ^ n := by rw [pow_add]
  rw [hqNp, hqN]
  ring

theorem finiteCoeff_step
    (q : ℂ) (hq : ‖q‖ < 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) (hnN : n < N) :
    (1 - q ^ N) * finiteCoeff q (N - 1) n =
      finiteCoeff q N n *
        ((1 - q ^ (N - n)) * (1 - q ^ (N + n))) := by
  have hlo : 1 ≤ N - n := by omega
  have hhi : 1 ≤ N + n := by omega
  have hPN := eulerFinite_pred q hN
  have hPlo := eulerFinite_pred q hlo
  have hPhi := eulerFinite_pred q hhi
  have hsub : (N - 1) - n = N - n - 1 := by omega
  have hadd : (N - 1) + n = N + n - 1 := by omega
  unfold finiteCoeff
  rw [hsub, hadd]
  field_simp [eulerFinite_ne_zero q hq]
  rw [hPN, hPlo, hPhi]
  ring

theorem finitePositiveTerm_step_interior
    (q : ℂ) (hq : ‖q‖ < 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) (hnN : n < N) :
    (1 + q ^ N) ^ 2 * finitePositiveTerm q N n -
        (1 - q ^ N) * finitePositiveTerm q (N - 1) n =
      q ^ N * residualTerm q N n := by
  have hnle : n ≤ N := Nat.le_of_lt hnN
  have hc := finiteCoeff_step q hq hN hn hnN
  have hb := step_bracket q hnle
  have hp := triangular_times_gap q hnle
  have hplus := one_add_qpow_ne_zero q hq hn
  unfold finitePositiveTerm residualTerm
  calc
    (1 + q ^ N) ^ 2 *
          (finiteCoeff q N n *
            (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n) /
              (1 + q ^ n))) -
        (1 - q ^ N) *
          (finiteCoeff q (N - 1) n *
            (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n) /
              (1 + q ^ n))) =
      finiteCoeff q N n *
        (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n) /
          (1 + q ^ n)) *
        ((1 + q ^ N) ^ 2 -
          (1 - q ^ (N - n)) * (1 - q ^ (N + n))) := by
      rw [show
        (1 - q ^ N) *
            (finiteCoeff q (N - 1) n *
              (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n) /
                (1 + q ^ n))) =
          ((1 - q ^ N) * finiteCoeff q (N - 1) n) *
            (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n) /
              (1 + q ^ n)) by ring,
        hc]
      ring
    _ = finiteCoeff q N n *
        (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n) /
          (1 + q ^ n)) *
        (q ^ (N - n) * (1 + q ^ n) ^ 2) := by rw [hb]
    _ = q ^ N * residualTerm q N n := by
      unfold residualTerm
      field_simp [hplus]
      rw [show finiteCoeff q N n *
          q ^ RNotesQseries.triangular n * q ^ (N - n) =
        finiteCoeff q N n *
          (q ^ RNotesQseries.triangular n * q ^ (N - n)) by ring]
      rw [hp]
      ring

theorem finiteBase_step (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ)
    (hN : 1 ≤ N) :
    (1 + q ^ N) ^ 2 * finiteBase q N =
      (1 - q ^ N) * finiteBase q (N - 1) := by
  have hNm1 : N - 1 + 1 = N := by omega
  have hposSplit :
      (∑ k ∈ Finset.range N, finitePositiveTerm q N (k + 1)) =
        (∑ k ∈ Finset.range (N - 1),
          finitePositiveTerm q N (k + 1)) +
          finitePositiveTerm q N N := by
    have hs := Finset.sum_range_succ
      (f := fun k => finitePositiveTerm q N (k + 1)) (N - 1)
    simpa [hNm1] using hs
  have hresSplit :
      (∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) +
          residualTerm q N N =
        -1 / eulerFinite q N := by
    have hfull := residual_sum q hq N hN
    have hs := Finset.sum_range_succ
      (f := fun k => residualTerm q N (k + 1)) (N - 1)
    have hsplit :
        (∑ k ∈ Finset.range N, residualTerm q N (k + 1)) =
          (∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) +
            residualTerm q N N := by
      simpa [hNm1] using hs
    rw [hsplit] at hfull
    exact hfull
  have hinterior :
      (1 + q ^ N) ^ 2 *
          (∑ k ∈ Finset.range (N - 1),
            finitePositiveTerm q N (k + 1)) -
        (1 - q ^ N) *
          (∑ k ∈ Finset.range (N - 1),
            finitePositiveTerm q (N - 1) (k + 1)) =
      q ^ N *
        (∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) := by
    calc
      (1 + q ^ N) ^ 2 *
            (∑ k ∈ Finset.range (N - 1),
              finitePositiveTerm q N (k + 1)) -
          (1 - q ^ N) *
            (∑ k ∈ Finset.range (N - 1),
              finitePositiveTerm q (N - 1) (k + 1)) =
        ∑ k ∈ Finset.range (N - 1),
          ((1 + q ^ N) ^ 2 * finitePositiveTerm q N (k + 1) -
            (1 - q ^ N) * finitePositiveTerm q (N - 1) (k + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
      _ = ∑ k ∈ Finset.range (N - 1),
          q ^ N * residualTerm q N (k + 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hklt : k < N - 1 := Finset.mem_range.mp hk
        simpa using finitePositiveTerm_step_interior q hq hN
          (show 1 ≤ k + 1 by omega) (show k + 1 < N by omega)
      _ = q ^ N *
          (∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) := by
        rw [Finset.mul_sum]
  have hzero :
      (1 + q ^ N) ^ 2 * finiteBase q N -
          (1 - q ^ N) * finiteBase q (N - 1) = 0 := by
    calc
      (1 + q ^ N) ^ 2 * finiteBase q N -
          (1 - q ^ N) * finiteBase q (N - 1) =
        ((1 + q ^ N) ^ 2 * (1 / (2 * eulerFinite q N)) -
          (1 - q ^ N) * (1 / (2 * eulerFinite q (N - 1)))) +
        2 *
          ((1 + q ^ N) ^ 2 *
              (∑ k ∈ Finset.range (N - 1),
                finitePositiveTerm q N (k + 1)) -
            (1 - q ^ N) *
              (∑ k ∈ Finset.range (N - 1),
                finitePositiveTerm q (N - 1) (k + 1))) +
        2 * ((1 + q ^ N) ^ 2 * finitePositiveTerm q N N) := by
          rw [finiteBase, finiteBase, hposSplit]
          ring
      _ = 2 * q ^ N / eulerFinite q N +
          2 *
            (q ^ N *
              (∑ k ∈ Finset.range (N - 1),
                residualTerm q N (k + 1))) +
          2 * (q ^ N * residualTerm q N N) := by
        rw [central_step q hq N hN, hinterior,
          finitePositiveTerm_step_top q hq N hN]
      _ = 2 * q ^ N *
          (1 / eulerFinite q N +
            ((∑ k ∈ Finset.range (N - 1),
              residualTerm q N (k + 1)) + residualTerm q N N)) := by
        ring
      _ = 0 := by rw [hresSplit]; ring
  exact sub_eq_zero.mp hzero

theorem finite_c_neg_one_base (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    finiteBase q N =
      eulerFinite q N / (2 * (minusFinite q N) ^ 2) := by
  induction N with
  | zero =>
      simp [finiteBase, eulerFinite, minusFinite]
  | succ N ih =>
      have hstep :
          (1 + q ^ (N + 1)) ^ 2 * finiteBase q (N + 1) =
            (1 - q ^ (N + 1)) * finiteBase q N := by
        simpa using finiteBase_step q hq (N + 1) (by omega)
      have hplus : 1 + q ^ (N + 1) ≠ 0 :=
        one_add_qpow_ne_zero q hq (by omega)
      have hplus2 : (1 + q ^ (N + 1)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 hplus
      calc
        finiteBase q (N + 1) =
            ((1 - q ^ (N + 1)) * finiteBase q N) /
              (1 + q ^ (N + 1)) ^ 2 := by
          apply (eq_div_iff hplus2).2
          simpa [mul_comm] using hstep
        _ = ((1 - q ^ (N + 1)) *
              (eulerFinite q N / (2 * (minusFinite q N) ^ 2))) /
              (1 + q ^ (N + 1)) ^ 2 := by rw [ih]
        _ = eulerFinite q (N + 1) /
            (2 * (minusFinite q (N + 1)) ^ 2) := by
          rw [eulerFinite_succ, minusFinite_succ]
          field_simp [minusFinite_ne_zero q hq N, hplus]

/-! ## Limit of the specialized finite precursor -/

noncomputable def cutoffCoeff (q : ℂ) (N m : ℕ) : ℂ :=
  if m + 1 ≤ N then
    eulerFinite q N * (eulerFinite q (N - (m + 1)))⁻¹ *
      (eulerFinite q (N + (m + 1)))⁻¹
  else
    0

noncomputable def cutoffTerm (q : ℂ) (N m : ℕ) : ℂ :=
  cutoffCoeff q N m * positiveTerm q (-1) (m + 1)

theorem tendsto_cutoffCoeff (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => cutoffCoeff q N m) atTop
      (𝓝 (qPochhammerInfinity q q)⁻¹) := by
  have hinf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hP := tendsto_finiteQPoch_atTop q q hq
  have hsub := hP.comp (Filter.tendsto_sub_atTop_nat (m + 1))
  have hadd := hP.comp (tendsto_add_atTop_nat (m + 1))
  have hmain :
      Tendsto (fun N : ℕ =>
          eulerFinite q N * (eulerFinite q (N - (m + 1)))⁻¹ *
            (eulerFinite q (N + (m + 1)))⁻¹)
        atTop
        (𝓝 (qPochhammerInfinity q q *
          (qPochhammerInfinity q q)⁻¹ *
            (qPochhammerInfinity q q)⁻¹)) := by
    exact (hP.mul (hsub.inv₀ hinf)).mul (hadd.inv₀ hinf)
  have hevent : ∀ᶠ N : ℕ in atTop,
      cutoffCoeff q N m =
        eulerFinite q N * (eulerFinite q (N - (m + 1)))⁻¹ *
          (eulerFinite q (N + (m + 1)))⁻¹ := by
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    simp [cutoffCoeff, hN]
  have hlimit :
      qPochhammerInfinity q q * (qPochhammerInfinity q q)⁻¹ *
          (qPochhammerInfinity q q)⁻¹ =
        (qPochhammerInfinity q q)⁻¹ := by
    field_simp [hinf]
  rw [← hlimit]
  exact hmain.congr' (hevent.mono fun _ h => h.symm)

theorem exists_cutoffCoeff_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N m : ℕ, ‖cutoffCoeff q N m‖ ≤ C := by
  have hP := tendsto_finiteQPoch_atTop q q hq
  have hinf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hPinv := hP.inv₀ hinf
  obtain ⟨C₀, hC₀⟩ :=
    (Metric.isBounded_range_of_tendsto _ hP).exists_norm_le
  obtain ⟨C₁, hC₁⟩ :=
    (Metric.isBounded_range_of_tendsto _ hPinv).exists_norm_le
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (eulerFinite q 0)).trans (hC₀ _ ⟨0, rfl⟩)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (eulerFinite q 0)⁻¹).trans (hC₁ _ ⟨0, rfl⟩)
  refine ⟨C₀ * C₁ * C₁, mul_nonneg (mul_nonneg hC₀0 hC₁0) hC₁0,
    fun N m => ?_⟩
  unfold cutoffCoeff
  split_ifs with hm
  · simp only [norm_mul]
    gcongr
    · exact hC₀ _ ⟨N, rfl⟩
    · exact hC₁ _ ⟨N - (m + 1), rfl⟩
    · exact hC₁ _ ⟨N + (m + 1), rfl⟩
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg hC₀0 hC₁0) hC₁0

theorem cutoffTerm_tendsto (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => cutoffTerm q N m) atTop
      (𝓝 ((qPochhammerInfinity q q)⁻¹ *
        positiveTerm q (-1) (m + 1))) := by
  exact (tendsto_cutoffCoeff q hq m).mul_const
    (positiveTerm q (-1) (m + 1))

theorem cutoffTerm_tsum_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' m : ℕ, cutoffTerm q N m) atTop
      (𝓝 (∑' m : ℕ,
        (qPochhammerInfinity q q)⁻¹ * positiveTerm q (-1) (m + 1))) := by
  obtain ⟨C, hC0, hC⟩ := exists_cutoffCoeff_norm_bound q hq
  have htail :
      Summable (fun m : ℕ => ‖positiveTerm q (-1) (m + 1)‖) := by
    exact (summable_nat_add_iff 1).2 (positiveTerm_summable q (-1) hq).norm
  have hbound :
      Summable (fun m : ℕ => C * ‖positiveTerm q (-1) (m + 1)‖) :=
    htail.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun m => cutoffTerm_tendsto q hq m)
  exact Eventually.of_forall fun N m => by
    unfold cutoffTerm
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N m)
      (norm_nonneg (positiveTerm q (-1) (m + 1)))

theorem finite_sum_eq_cutoffTerm_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, finitePositiveTerm q N (k + 1)) =
      ∑' m : ℕ, cutoffTerm q N m := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro m hm
    have hmN : m + 1 ≤ N := Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hm)
    unfold cutoffTerm finitePositiveTerm finiteCoeff cutoffCoeff positiveTerm
    rw [if_pos hmN]
    simp only [div_eq_mul_inv, mul_inv_rev, neg_mul, one_mul, sub_neg_eq_add]
    ring
  · intro m hm
    have hmN : ¬m + 1 ≤ N := by
      intro hle
      apply hm
      exact Finset.mem_range.mpr (by omega)
    simp only [cutoffTerm, cutoffCoeff, if_neg hmN, zero_mul]

theorem negativeTerm_neg_one (q : ℂ) (m : ℕ) :
    negativeTerm q (-1) m = positiveTerm q (-1) (m + 1) := by
  unfold negativeTerm positiveTerm
  rw [show (-1 : ℂ) - q ^ (m + 1) = -(1 + q ^ (m + 1)) by ring,
    div_neg]
  ring

theorem positiveTerm_neg_one_zero (q : ℂ) :
    positiveTerm q (-1) 0 = 1 / 2 := by
  norm_num [positiveTerm, RNotesQseries.triangular]

theorem series_neg_one_eq (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    series q (-1) =
      1 / 2 + 2 * ∑' m : ℕ, positiveTerm q (-1) (m + 1) := by
  have hpos := positiveTerm_summable q (-1) hq
  have hneg := negativeTerm_summable q (-1) hq (by norm_num)
  rw [series_eq_halves q (-1) hq hq0 (by norm_num),
    hpos.tsum_eq_zero_add, positiveTerm_neg_one_zero]
  have hnegSum :
      (∑' m : ℕ, negativeTerm q (-1) m) =
        ∑' m : ℕ, positiveTerm q (-1) (m + 1) :=
    tsum_congr (negativeTerm_neg_one q)
  rw [hnegSum]
  ring

theorem finiteBase_tendsto_series_neg_one_div_euler
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Tendsto (fun N : ℕ => finiteBase q N) atTop
      (𝓝 (series q (-1) / qPochhammerInfinity q q)) := by
  have hinf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hcentral :
      Tendsto (fun N : ℕ => 1 / (2 * eulerFinite q N)) atTop
        (𝓝 (1 / (2 * qPochhammerInfinity q q))) := by
    exact tendsto_const_nhds.div
      (tendsto_const_nhds.mul (tendsto_finiteQPoch_atTop q q hq))
      (mul_ne_zero (by norm_num) hinf)
  have htail := cutoffTerm_tsum_tendsto q hq
  have htail2 :
      Tendsto (fun N : ℕ => (2 : ℂ) * ∑' m : ℕ, cutoffTerm q N m)
        atTop
        (𝓝 ((2 : ℂ) * ∑' m : ℕ,
          (qPochhammerInfinity q q)⁻¹ * positiveTerm q (-1) (m + 1))) :=
    tendsto_const_nhds.mul htail
  have hraw := hcentral.add htail2
  have hseq :
      Tendsto (fun N : ℕ => finiteBase q N) atTop
        (𝓝 (1 / (2 * qPochhammerInfinity q q) +
          2 * ∑' m : ℕ,
            (qPochhammerInfinity q q)⁻¹ *
              positiveTerm q (-1) (m + 1))) := by
    refine hraw.congr' (Eventually.of_forall fun N => ?_)
    change 1 / (2 * eulerFinite q N) +
        2 * (∑' m : ℕ, cutoffTerm q N m) = finiteBase q N
    rw [finiteBase, finite_sum_eq_cutoffTerm_tsum]
  have hfactor :
      (∑' m : ℕ, (qPochhammerInfinity q q)⁻¹ *
          positiveTerm q (-1) (m + 1)) =
        (qPochhammerInfinity q q)⁻¹ *
          ∑' m : ℕ, positiveTerm q (-1) (m + 1) := by
    rw [tsum_mul_left]
  have hvalue :
      1 / (2 * qPochhammerInfinity q q) +
          2 * ∑' m : ℕ, (qPochhammerInfinity q q)⁻¹ *
            positiveTerm q (-1) (m + 1) =
        series q (-1) / qPochhammerInfinity q q := by
    rw [hfactor, series_neg_one_eq q hq hq0]
    field_simp [hinf]
  rw [hvalue] at hseq
  exact hseq

theorem finiteBase_rhs_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => eulerFinite q N / (2 * (minusFinite q N) ^ 2))
      atTop
      (𝓝 (qPochhammerInfinity q q /
        (2 * qPochhammerInfinity (-q) q ^ 2))) := by
  have hminus : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
      (minusFinite_ne_zero q hq)
  have hden :
      Tendsto (fun N : ℕ => (2 : ℂ) * (minusFinite q N) ^ 2) atTop
        (𝓝 ((2 : ℂ) * qPochhammerInfinity (-q) q ^ 2)) := by
    exact tendsto_const_nhds.mul
      ((tendsto_finiteQPoch_atTop (-q) q hq).pow 2)
  exact (tendsto_finiteQPoch_atTop q q hq).div hden
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hminus))

theorem series_neg_one_product
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    series q (-1) =
      qPochhammerInfinity q q ^ 2 /
        (2 * qPochhammerInfinity (-q) q ^ 2) := by
  have hleft := finiteBase_tendsto_series_neg_one_div_euler q hq hq0
  have hright := finiteBase_rhs_tendsto q hq
  have hsame :
      Tendsto (fun N : ℕ => finiteBase q N) atTop
        (𝓝 (qPochhammerInfinity q q /
          (2 * qPochhammerInfinity (-q) q ^ 2))) := by
    exact hright.congr' (Eventually.of_forall fun N =>
      (finite_c_neg_one_base q hq N).symm)
  have heq := tendsto_nhds_unique hleft hsame
  have hinf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  calc
    series q (-1) =
        (series q (-1) / qPochhammerInfinity q q) *
          qPochhammerInfinity q q := by field_simp [hinf]
    _ = (qPochhammerInfinity q q /
          (2 * qPochhammerInfinity (-q) q ^ 2)) *
        qPochhammerInfinity q q := by rw [heq]
    _ = qPochhammerInfinity q q ^ 2 /
        (2 * qPochhammerInfinity (-q) q ^ 2) := by ring

/-! ## Transport along the exceptional parameter orbit -/

private theorem thetaForwardInteger_pred (n : ℤ) :
    thetaForwardInteger (n - 1) = thetaBackwardInteger n := by
  unfold thetaForwardInteger thetaBackwardInteger
  congr 1
  ring

private theorem two_mul_thetaForwardInteger (n : ℤ) :
    2 * thetaForwardInteger n = n * (n + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

private theorem two_mul_thetaBackwardInteger (n : ℤ) :
    2 * thetaBackwardInteger n = n * (n - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1 <;> (try rfl)
    ring
  exact Int.ediv_mul_cancel hdiv

private theorem thetaInteger_sum (n : ℤ) :
    thetaForwardInteger n + thetaBackwardInteger n = n ^ 2 := by
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n]

private theorem negOneZpow_sq (n : ℤ) :
    (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : Even n := ⟨k, hk⟩
    have hsq : Even (n ^ 2) := ⟨2 * k ^ 2, by rw [hk]; ring⟩
    simp [neg_one_zpow_eq_ite, hn, hsq]
  · have hn : ¬Even n := by
      rintro ⟨j, hj⟩
      rw [hk] at hj
      omega
    have hsq : ¬Even (n ^ 2) := by
      rintro ⟨j, hj⟩
      rw [hk] at hj
      ring_nf at hj
      omega
    simp [neg_one_zpow_eq_ite, hn, hsq]

private theorem auxiliaryThetaTerm_eq
    (q : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-1) (-q) n =
      (-1 : ℂ) ^ n * q ^ thetaBackwardInteger n := by
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  unfold ramanujanThetaTerm
  rw [← zpow_natCast, thetaForwardExponent_cast,
    ← zpow_natCast, thetaBackwardExponent_cast]
  rw [show (-q : ℂ) = (-1 : ℂ) * q by ring, mul_zpow]
  rw [show
      (-1 : ℂ) ^ thetaForwardInteger n *
          ((-1 : ℂ) ^ thetaBackwardInteger n *
            q ^ thetaBackwardInteger n) =
        ((-1 : ℂ) ^ thetaForwardInteger n *
          (-1 : ℂ) ^ thetaBackwardInteger n) *
            q ^ thetaBackwardInteger n by ring]
  rw [← zpow_add₀ hm1, thetaInteger_sum, negOneZpow_sq]

private theorem term_parameter_step_pointwise
    (q c : ℂ) (hq0 : q ≠ 0) (horbit : OrbitAvoid q c) (n : ℤ) :
    term q (c * q) (n - 1) =
      -ramanujanThetaTerm (-1) (-q) n - c * term q c n := by
  have hden : 1 - c * q ^ n ≠ 0 :=
    one_sub_c_mul_zpow_ne_zero hq0 horbit n
  have hpow : q ^ (n - 1) * q = q ^ n := by
    calc
      q ^ (n - 1) * q = q ^ (n - 1) * q ^ (1 : ℤ) := by rw [zpow_one]
      _ = q ^ ((n - 1) + 1) := (zpow_add₀ hq0 (n - 1) 1).symm
      _ = q ^ n := by congr 1; ring
  have hsign : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
    rw [show n - 1 = n + (-1) by ring, zpow_add₀ (by norm_num)]
    norm_num
  unfold term
  rw [← zpow_natCast, thetaForwardExponent_cast,
    ← zpow_natCast, thetaForwardExponent_cast,
    thetaForwardInteger_pred, hsign]
  rw [show 1 - c * q * q ^ (n - 1) = 1 - c * q ^ n by
    congr 1
    calc
      c * q * q ^ (n - 1) = c * (q ^ (n - 1) * q) := by ring
      _ = c * q ^ n := by rw [hpow]]
  rw [auxiliaryThetaTerm_eq q n]
  have htri :
      thetaBackwardInteger n + n = thetaForwardInteger n := by
    nlinarith [two_mul_thetaForwardInteger n,
      two_mul_thetaBackwardInteger n]
  have hnum :
      q ^ thetaBackwardInteger n * q ^ n =
        q ^ thetaForwardInteger n := by
    rw [← zpow_add₀ hq0, htri]
  field_simp [hden]
  rw [hnum.symm]
  ring

theorem series_parameter_step
    (q c : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hc0 : c ≠ 0) (horbit : OrbitAvoid q c) :
    series q (c * q) = -c * series q c := by
  have hcq0 : c * q ≠ 0 := mul_ne_zero hc0 hq0
  have hsleft := term_summable q (c * q) hq hq0 hcq0
  have hsright := term_summable q c hq hq0 hc0
  have htheta : Summable (ramanujanThetaTerm (-1) (-q)) := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa using hq
  have hreindex :
      (∑' n : ℤ, term q (c * q) (n - 1)) = series q (c * q) := by
    change (∑' n : ℤ, term q (c * q) ((Equiv.addRight (-1)) n)) = _
    exact (Equiv.addRight (-1)).tsum_eq (term q (c * q))
  rw [← hreindex]
  have hsplit := htheta.neg.tsum_add (hsright.mul_left (-c))
  calc
    (∑' n : ℤ, term q (c * q) (n - 1)) =
        ∑' n : ℤ,
          (-ramanujanThetaTerm (-1) (-q) n + (-c) * term q c n) := by
      apply tsum_congr
      intro n
      first | exact term_parameter_step_pointwise q c hq0 horbit n | (have hsimpa_aux := term_parameter_step_pointwise q c hq0 horbit n; simp [mul_assoc] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := term_parameter_step_pointwise q c hq0 horbit n; simp [mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [mul_assoc] using term_parameter_step_pointwise q c hq0 horbit n
    _ = (∑' n : ℤ, -ramanujanThetaTerm (-1) (-q) n) +
          ∑' n : ℤ, (-c) * term q c n := hsplit
    _ = -(ramanujanTheta (-1) (-q)) + (-c) * series q c := by
      rw [tsum_neg, tsum_mul_left]
      rfl
    _ = -c * series q c := by
      rw [ramanujanTheta_neg_one (-q) (by simpa using hq)]
      ring

theorem one_add_zpow_ne_zero
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℤ) :
    1 + q ^ k ≠ 0 := by
  cases k with
  | ofNat n =>
      change 1 + q ^ n ≠ 0
      by_cases hn : n = 0
      · subst n
        norm_num
      · intro hzero
        have heq : q ^ n = -1 := eq_neg_of_add_eq_zero_right hzero
        have hnorm : ‖q ^ n‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq hn
        rw [heq, norm_neg, norm_one] at hnorm
        exact (lt_irrefl 1) hnorm
  | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast]
      intro hzero
      have hpow0 : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq0
      have hinv : (q ^ (n + 1))⁻¹ = -1 :=
        eq_neg_of_add_eq_zero_right hzero
      have hpow : q ^ (n + 1) = -1 := by
        have h := congrArg Inv.inv hinv
        simpa [hpow0] using h
      have hnorm : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [hpow, norm_neg, norm_one] at hnorm
      exact (lt_irrefl 1) hnorm

theorem orbitAvoid_neg_zpow
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℤ) :
    OrbitAvoid q (-(q ^ (-m))) := by
  intro k heq
  have hqm0 : q ^ m ≠ 0 := zpow_ne_zero m hq0
  have hleft : q ^ (-m) * q ^ m = 1 := by
    rw [← zpow_add₀ hq0]
    simp
  have hright : q ^ k * q ^ m = q ^ (k + m) := by
    rw [zpow_add₀ hq0]
  have hmul := congrArg (fun z : ℂ => z * q ^ m) heq
  change -(q ^ (-m)) * q ^ m = q ^ k * q ^ m at hmul
  rw [neg_mul, hleft, hright] at hmul
  exact one_add_zpow_ne_zero q hq hq0 (k + m) (by
    rw [hmul.symm]
    ring)

private theorem thetaForwardInteger_succ (m : ℤ) :
    thetaForwardInteger (m + 1) = thetaForwardInteger m + (m + 1) := by
  nlinarith [two_mul_thetaForwardInteger (m + 1),
    two_mul_thetaForwardInteger m]

private theorem thetaForwardInteger_pred' (m : ℤ) :
    thetaForwardInteger (m - 1) = thetaForwardInteger m - m := by
  nlinarith [two_mul_thetaForwardInteger (m - 1),
    two_mul_thetaForwardInteger m]

theorem series_neg_q_neg_zpow
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℤ) :
    series q (-(q ^ (-m))) =
      q ^ thetaForwardInteger m * series q (-1) := by
  refine Int.inductionOn' m 0 ?_ ?_ ?_
  · simp [thetaForwardInteger]
  · intro m _ ih
    have hc0 : -(q ^ (-(m + 1))) ≠ 0 :=
      neg_ne_zero.mpr (zpow_ne_zero _ hq0)
    have hrec := series_parameter_step q (-(q ^ (-(m + 1))))
      hq hq0 hc0 (orbitAvoid_neg_zpow q hq hq0 (m + 1))
    have hparam :
        -(q ^ (-(m + 1))) * q = -(q ^ (-m)) := by
      rw [neg_mul]
      congr 1
      calc
        q ^ (-(m + 1)) * q = q ^ (-(m + 1)) * q ^ (1 : ℤ) := by
          rw [zpow_one]
        _ = q ^ (-(m + 1) + 1) :=
          (zpow_add₀ hq0 (-(m + 1)) 1).symm
        _ = q ^ (-m) := by congr 1; ring
    rw [hparam, neg_neg] at hrec
    have hcancel : q ^ (m + 1) * q ^ (-(m + 1)) = 1 := by
      rw [← zpow_add₀ hq0]
      rw [show m + 1 + -(m + 1) = 0 by ring, zpow_zero]
    calc
      series q (-(q ^ (-(m + 1)))) =
          1 * series q (-(q ^ (-(m + 1)))) := by ring
      _ = (q ^ (m + 1) * q ^ (-(m + 1))) *
            series q (-(q ^ (-(m + 1)))) := by
        rw [hcancel]
      _ = q ^ (m + 1) *
            (q ^ (-(m + 1)) *
              series q (-(q ^ (-(m + 1))))) := by ring
      _ = q ^ (m + 1) * series q (-(q ^ (-m))) := by rw [hrec]
      _ = q ^ (m + 1) *
            (q ^ thetaForwardInteger m * series q (-1)) := by rw [ih]
      _ = q ^ thetaForwardInteger (m + 1) * series q (-1) := by
        rw [show q ^ (m + 1) *
            (q ^ thetaForwardInteger m * series q (-1)) =
          (q ^ (m + 1) * q ^ thetaForwardInteger m) *
            series q (-1) by ring,
          ← zpow_add₀ hq0, add_comm, thetaForwardInteger_succ]
  · intro m _ ih
    have hc0 : -(q ^ (-m)) ≠ 0 :=
      neg_ne_zero.mpr (zpow_ne_zero _ hq0)
    have hrec := series_parameter_step q (-(q ^ (-m)))
      hq hq0 hc0 (orbitAvoid_neg_zpow q hq hq0 m)
    have hparam : -(q ^ (-m)) * q = -(q ^ (-(m - 1))) := by
      rw [neg_mul]
      congr 1
      calc
        q ^ (-m) * q = q ^ (-m) * q ^ (1 : ℤ) := by rw [zpow_one]
        _ = q ^ (-m + 1) := (zpow_add₀ hq0 (-m) 1).symm
        _ = q ^ (-(m - 1)) := by congr 1; ring
    rw [hparam, neg_neg] at hrec
    calc
      series q (-(q ^ (-(m - 1)))) =
          q ^ (-m) * series q (-(q ^ (-m))) := hrec
      _ = q ^ (-m) *
            (q ^ thetaForwardInteger m * series q (-1)) := by rw [ih]
      _ = q ^ thetaForwardInteger (m - 1) * series q (-1) := by
        rw [show q ^ (-m) *
            (q ^ thetaForwardInteger m * series q (-1)) =
          (q ^ (-m) * q ^ thetaForwardInteger m) *
            series q (-1) by ring,
          ← zpow_add₀ hq0, thetaForwardInteger_pred']
        congr 2
        ring

end RNotes.PartI.Chapter12.Entry_12_2_2


