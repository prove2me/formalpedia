-- Prove2me | Definitions.hex_f9.hex_fb.Def_V2T5a_SmallFsq
-- name    : V2T5a_SmallFsq
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T23:16:29.755784+00:00
-- url     : https://prove2.me/theorems/f9fbfd5c-683a-5e0a-9656-635afc1294c9
-- title:
--   V2T5a_SmallFsq
-- statement:
--   [H, p.83] f(X) <= 1.27X: definitions and tail estimates

import Mathlib

theorem ite_eq_left {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h


/-!
# `f(X) ≤ 1.27 X` ([H, p. 83]), with kernel-checked numerics

`f(X) = #{m ≤ X squarefree} + (X²/2) ∑_{m > X squarefree} 1/m²`. With `n = ⌊X⌋`,
`f(X) = Q(n) + (X²/2) S(n)`, where `Q(n)` counts the squarefree `m ≤ n` and
`S(n) = ∑_{m > n squarefree} 1/m²`.
* `n ≥ 200`: `Q(n) ≤ n − ⌊n/4⌋` (no multiple of `4` is squarefree) and `S(n) ≤ ∑_{m > n} 1/m² ≤ 1/n`.
* `n < 200`: `Q(n) ≤ Q_c(n)` and `S(n) ≤ ∑_{n < m ≤ M} c(m)/m² + 1/M`, where `c(m) ∈ {0, 1}` is a
  trial-division test that every squarefree `m ≠ 0` passes and `M = 3000` for `n = 2`, `M = 400`
  otherwise. `X ↦ 1.27X − Q_c − (X²/2) S_c` is concave, so it suffices to check `X = n` and `X = n + 1`.
  These rational inequalities are checked by `decide +kernel`. The maximum, `f(2)/2 = 15/π² − 1/4 =
  1.26982…`, is the tightest case.
-/

open Finset

namespace TernaryGoldbach.Prelim.Small

/-- The summand of `f(X)`. -/
noncomputable def fsqTerm (X : ℝ) (m : ℕ) : ℝ :=
  if Squarefree m ∧ m ≠ 0 then (if (m : ℝ) ≤ X then 1 else X ^ 2 / (2 * (m : ℝ) ^ 2)) else 0

/-- `[m squarefree, m ≠ 0]`. -/
noncomputable def sqInd (m : ℕ) : ℝ := if Squarefree m ∧ m ≠ 0 then 1 else 0

theorem sqInd_nonneg (m : ℕ) : 0 ≤ sqInd m := by unfold sqInd; split_ifs <;> norm_num

theorem sqInd_le_one (m : ℕ) : sqInd m ≤ 1 := by unfold sqInd; split_ifs <;> norm_num

theorem summable_fsqTerm (X : ℝ) : Summable (fsqTerm X) := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (1 + X ^ 2))
  · unfold fsqTerm; split_ifs <;> positivity
  · unfold fsqTerm
    split_ifs with h1 h2
    · have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1.2
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have : (m : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      linarith
    · have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1.2
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg X, sq_nonneg (m : ℝ)]
    · positivity

/-- Trial division: `m ≠ 0` and no `d²` with `2 ≤ d ≤ 56`, `d² ≤ m`, divides `m`. -/
def sqCheck (m : ℕ) : Bool :=
  m != 0 && (List.range' 2 55).all (fun d => m < d * d || m % (d * d) != 0)

def cq (m : ℕ) : ℚ := if sqCheck m then 1 else 0

theorem sqCheck_of_squarefree {m : ℕ} (h : Squarefree m) (hm : m ≠ 0) : sqCheck m = true := by
  unfold sqCheck
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hm, not_false_eq_true, true_and,
    List.all_eq_true, List.mem_range'_1, Bool.or_eq_true, decide_eq_true_eq]
  intro d hd
  by_contra hc
  push Not at hc
  have hdvd : d * d ∣ m := Nat.dvd_of_mod_eq_zero hc.2
  have hu := h d hdvd
  rw [Nat.isUnit_iff] at hu
  omega

theorem sqInd_le_cq (m : ℕ) : sqInd m ≤ ((cq m : ℚ) : ℝ) := by
  unfold sqInd cq
  by_cases h : Squarefree m ∧ m ≠ 0
  · rw [ite_eq_left h, ite_eq_left (sqCheck_of_squarefree h.1 h.2)]; norm_num
  · rw [ite_eq_right h]; split_ifs <;> norm_num

/-- `∑_{k ≥ 0} 1/(k + M)² ≤ 1/(M − 1)` for `M ≥ 2`. -/
theorem tsum_inv_sq_tail {M : ℕ} (hM : 2 ≤ M) :
    ∑' k : ℕ, 1 / ((k + M : ℕ) : ℝ) ^ 2 ≤ 1 / ((M : ℝ) - 1) := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have key : ∀ K : ℕ, ∑ k ∈ range K, 1 / ((k + M : ℕ) : ℝ) ^ 2 ≤
      1 / ((M : ℝ) - 1) - 1 / ((K : ℝ) + M - 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ]
      have hx : (2 : ℝ) ≤ (K : ℝ) + M := by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith
      have h1 : 1 / ((K + M : ℕ) : ℝ) ^ 2 ≤ 1 / ((K : ℝ) + M - 1) - 1 / (((K + 1 : ℕ) : ℝ) + M - 1) := by
        push_cast
        rw [show (K : ℝ) + 1 + M - 1 = K + M by ring, div_sub_div _ _ (by linarith) (by linarith),
          div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      linarith
  refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun K => ?_
  have h := key K
  have : 0 ≤ 1 / ((K : ℝ) + M - 1) := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    exact div_nonneg zero_le_one (by linarith)
  linarith

theorem summable_sqInd_div (N : ℕ) :
    Summable (fun k : ℕ => sqInd (k + N) / ((k + N : ℕ) : ℝ) ^ 2) := by
  have hs : Summable (fun k : ℕ => 1 / ((k + N : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff N).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (sqInd_nonneg _) (by positivity))
    (fun k => ?_) hs
  exact div_le_div_of_nonneg_right (sqInd_le_one _) (by positivity)

/-- The tail `∑_{m ≥ N} [m sq-free]/m² ≤ ∑_{N ≤ m < N + L} c(m)/m² + 1/(N + L − 1)`. -/
theorem tail_le (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ∑' k, sqInd (k + N) / ((k + N : ℕ) : ℝ) ^ 2 ≤
      ∑ k ∈ range L, ((cq (k + N) : ℚ) : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 + 1 / (((L + N : ℕ) : ℝ) - 1) := by
  set g : ℕ → ℝ := fun k => sqInd (k + N) / ((k + N : ℕ) : ℝ) ^ 2 with hg
  have hgs : Summable g := summable_sqInd_div N
  have hsplit := hgs.sum_add_tsum_nat_add L
  have hfin : ∑ k ∈ range L, g k ≤ ∑ k ∈ range L, ((cq (k + N) : ℚ) : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 :=
    sum_le_sum fun k _ => div_le_div_of_nonneg_right (sqInd_le_cq _) (by positivity)
  have hs : Summable (fun k : ℕ => 1 / ((k + (L + N) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (L + N)).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have htail : ∑' k, g (k + L) ≤ ∑' k, 1 / ((k + (L + N) : ℕ) : ℝ) ^ 2 := by
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff L).2 hgs) hs
    simp only [hg]
    rw [show k + L + N = k + (L + N) by omega]
    exact div_le_div_of_nonneg_right (sqInd_le_one _) (by positivity)
  have h2 := tsum_inv_sq_tail (M := L + N) (by omega)
  rw [← hsplit]
  linarith

/-- `f(X) = Q(n) + (X²/2) S(n)` for `n = ⌊X⌋`. -/
theorem fsq_split {X : ℝ} (hX : 0 ≤ X) :
    ∑' m, fsqTerm X m = ∑ m ∈ range (⌊X⌋₊ + 1), sqInd m +
      X ^ 2 / 2 * ∑' k, sqInd (k + (⌊X⌋₊ + 1)) / ((k + (⌊X⌋₊ + 1) : ℕ) : ℝ) ^ 2 := by
  set n := ⌊X⌋₊
  rw [← (summable_fsqTerm X).sum_add_tsum_nat_add (n + 1), ← tsum_mul_left]
  congr 1
  · refine sum_congr rfl fun m hm => ?_
    have hmX : (m : ℝ) ≤ X :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hm))).trans (Nat.floor_le hX)
    unfold fsqTerm sqInd
    split_ifs <;> simp_all
  · refine tsum_congr fun k => ?_
    have hX' : X < ((k + (n + 1) : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one X
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    unfold fsqTerm sqInd
    split_ifs with h1 h2
    · linarith
    · field_simp
    · simp

/-- The kernel-checked part. -/
def Mn (n : ℕ) : ℕ := if n = 2 then 3000 else 400

def Qc (n : ℕ) : ℚ := ∑ m ∈ range (n + 1), cq m

def Sc (n : ℕ) : ℚ :=
  ∑ k ∈ range (Mn n - n), cq (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℚ) ^ 2 + 1 / (Mn n : ℚ)

def chkN (n : ℕ) : Bool :=
  decide (Qc n + (n : ℚ) ^ 2 / 2 * Sc n ≤ 127 / 100 * n) &&
    decide (Qc n + ((n : ℚ) + 1) ^ 2 / 2 * Sc n ≤ 127 / 100 * (n + 1))

end TernaryGoldbach.Prelim.Small


