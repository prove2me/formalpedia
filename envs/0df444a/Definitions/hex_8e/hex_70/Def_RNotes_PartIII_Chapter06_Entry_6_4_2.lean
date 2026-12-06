-- Prove2me | Definitions.hex_8e.hex_70.Def_RNotes_PartIII_Chapter06_Entry_6_4_2
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:01:55.034803+00:00
-- url     : https://prove2.me/theorems/8e70741d-65a8-5d2b-a75e-56eaace5d80e
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_2
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 33 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_2 of the rnote repository at 10f18208.

import Definitions.hex_4a.hex_55.Def_RNotes_PartIII_Basic
import Definitions.hex_d5.hex_6b.Def_RNotes_PartIII_Chapter06_GeneralizedPartition
import Definitions.hex_d9.hex_40.Def_RNotesQseries_Pending_Chapter17_Hirschhorn_Mod11
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_82.hex_ec.Def_RNotesQseries_Chapter01
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.Rat.Defs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 6.4.2 (lost notebook p. 189) — a FALSE claim of Ramanujan

Andrews–Berndt, Part III, printed pages 193–194 (one-based PDF pages 202–203
of `book3 partition function.pdf`), §6.4 "Two Beautiful, False, but
Correctable Claims of Ramanujan".

Printed (6.4.2): for each positive integer `s`,

    1/(q;q)_∞^{24s} =: Σ_{n≥0} u_n(s) qⁿ.

Printed Entry 6.4.2, (6.4.3): with `B_j` the Bernoulli numbers and
`σ_k(n) = Σ_{d∣n} d^k`, for any positive integer `s`,

    B_{12s+2}/(24s+4) · u_s(s) = Σ_{k=0}^{s-1} σ_{12s+1}(k+1) u_k(s).

**The book states that this is false.**  Printed p. 194: for `s = 1` it reduces
to (6.4.4), `B₁₄/28 · u₁(1) = σ₁₃(1) u₀(1) = 1`, which is true; "However,
unfortunately, (6.4.3) is false in general.  We checked (6.4.3) for `s = 2, 3`
and found that (6.4.3) fails to hold."  The corrected version is Entry 6.4.3.

So the faithful theorem is the book's own verdict, `entry_6_4_2` below: the
claim holds at `s = 1` and fails at `s = 2` and `s = 3`.  The literal printed
claim is recorded as `literalStatement`, and `entry_6_4_2_literal_false`
derives its negation.

Master check, exact rational arithmetic: the claim holds at `s = 1` and fails
at every `s = 2, …, 5`.

## History

This file previously held a fabricated `Σ p(11n+6) qⁿ = 11 Q₁₁²/Q₁³ + …`,
which is false (wrong at `n = 1` by 143) and is not this entry at all.  See
`docs/PART3_CH06_IS_FABRICATED.md`.  Replaced by the master, 2026-09-22, on
Xiang's instruction, from the rendered printed page.
-/

namespace RNotes.PartIII.Chapter06.Entry_6_4_2

open RNotes.PartIII.Chapter06.GeneralizedPartition
open scoped BigOperators
open RNotesQseries.PartIV.Ch19
open RNotesQseries.Ch01
open PowerSeries
open Finset

/-- `u_n(s)`, defined by (6.4.2): `1/(q;q)_∞^{24s} = Σ u_n(s) qⁿ`. -/
noncomputable def u (s n : ℕ) : ℤ := genPartition (24 * s) n

/-! ### Helper definitions for u_s(k) values

Key fact: qPochInfPS = invOfUnit partitionGenFun 1, so 1/(q;q)^m = partitionGenFun^m.
The low coefficients of partitionGenFun are partitionCount 0..3 = 1,1,2,3.
-/

/-- coefficients `q^0..q^3` of `partitionGenFun ℤ ^ m`, by convolution -/
def pRow : ℕ → List ℤ
  | 0 => [1, 0, 0, 0]
  | m + 1 => (List.range 4).map fun n =>
      ∑ i ∈ range (n + 1), ([1, 1, 2, 3] : List ℤ).getD i 0 * (pRow m).getD (n - i) 0

theorem coeff_partitionGenFun_low (i : ℕ) (hi : i < 4) :
    coeff i (partitionGenFun ℤ) = ([1, 1, 2, 3] : List ℤ).getD i 0 := by
  rw [coeff_partitionGenFun_int]
  interval_cases i <;> simp [RNotesQseries.Ch01.partitionCount_zero,
    RNotesQseries.Ch01.partitionCount_one, RNotesQseries.Ch01.partitionCount_two,
    RNotesQseries.Ch01.partitionCount_three]

theorem coeff_partitionGenFun_pow_low (m n : ℕ) (hn : n < 4) :
    coeff n (partitionGenFun ℤ ^ m) = (pRow m).getD n 0 := by
  induction m generalizing n with
  | zero => interval_cases n <;> simp [pRow, coeff_one]
  | succ m ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [pRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn,
      Option.map_some, Option.getD_some]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [coeff_partitionGenFun_low i (by omega), ih (n - i) (by omega)]
    simp [List.getD_eq_getElem?_getD]

theorem invOfUnit_qPochInfPS_pow (m : ℕ) :
    invOfUnit (qPochInfPS ℤ ^ m) 1 = partitionGenFun ℤ ^ m := by
  have hc : constantCoeff (qPochInfPS ℤ ^ m) = 1 := by
    rw [map_pow]
    have : constantCoeff (qPochInfPS ℤ) = 1 := by
      have h := congrArg constantCoeff (partitionGenFun_mul_qPochInfPS ℤ)
      rw [map_mul, map_one] at h
      have h2 : constantCoeff (partitionGenFun ℤ) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_partitionGenFun_low 0 (by norm_num)]; rfl
      rw [h2, one_mul] at h; exact h
    rw [this, one_pow]
  have h1 := mul_invOfUnit (qPochInfPS ℤ ^ m) 1 (by rw [hc]; rfl)
  have hab : partitionGenFun ℤ ^ m * qPochInfPS ℤ ^ m = 1 := by
    rw [← mul_pow, partitionGenFun_mul_qPochInfPS, one_pow]
  calc invOfUnit (qPochInfPS ℤ ^ m) 1
      = (partitionGenFun ℤ ^ m * qPochInfPS ℤ ^ m) * invOfUnit (qPochInfPS ℤ ^ m) 1 := by
        rw [hab, one_mul]
    _ = partitionGenFun ℤ ^ m * (qPochInfPS ℤ ^ m * invOfUnit (qPochInfPS ℤ ^ m) 1) := by ring
    _ = partitionGenFun ℤ ^ m := by rw [h1]; simp

theorem u_eq_pRow (s k : ℕ) (hs : 0 < s) (hk : k < 4) : u s k = (pRow (24 * s)).getD k 0 := by
  rw [← coeff_partitionGenFun_pow_low _ _ hk, ← invOfUnit_qPochInfPS_pow]
  unfold u genPartition eulerZPow
  have h1 : ¬ ((k : ℤ) < 0) := by omega
  simp only [h1, if_false]
  have h2 : ¬ (0 : ℤ) ≤ -(24 * (s : ℤ)) := by omega
  rw [if_neg h2]
  have h3 : (-(-(24 * (s : ℤ)))).toNat = 24 * s := by omega
  rw [h3, Int.toNat_natCast]

/-! ### Helper lemmas for u_s(k) values

Python computation (verified):
- u_0(1) = 1, u_1(1) = 24
- u_0(2) = 1, u_1(2) = 48, u_2(2) = 1224
- u_0(3) = 1, u_1(3) = 72, u_2(3) = 2700, u_3(3) = 70080
-/

/-- u_0(1) = 1 -/
private lemma u_0_1 : u 1 0 = 1 := by
  rw [u_eq_pRow 1 0 (by norm_num) (by norm_num)]
  decide +kernel

/-- u_1(1) = 24 -/
private lemma u_1_1 : u 1 1 = 24 := by
  rw [u_eq_pRow 1 1 (by norm_num) (by norm_num)]
  decide +kernel

/-- u_0(2) = 1 -/
private lemma u_0_2 : u 2 0 = 1 := by
  rw [u_eq_pRow 2 0 (by norm_num) (by norm_num)]
  decide +kernel

/-- u_1(2) = 48 -/
private lemma u_1_2 : u 2 1 = 48 := by
  rw [u_eq_pRow 2 1 (by norm_num) (by norm_num)]
  decide +kernel

/-- u_2(2) = 1224 -/
private lemma u_2_2 : u 2 2 = 1224 := by
  rw [u_eq_pRow 2 2 (by norm_num) (by norm_num)]
  decide +kernel

/-- u_0(3) = 1 -/
private lemma u_0_3 : u 3 0 = 1 := by
  rw [u_eq_pRow 3 0 (by norm_num) (by norm_num)]
  decide +kernel

/-- u_1(3) = 72 -/
private lemma u_1_3 : u 3 1 = 72 := by
  rw [u_eq_pRow 3 1 (by norm_num) (by norm_num)]
  decide +kernel

/-- u_2(3) = 2700 -/
private lemma u_2_3 : u 3 2 = 2700 := by
  rw [u_eq_pRow 3 2 (by norm_num) (by norm_num)]
  decide +kernel

/-- u_3(3) = 70080 -/
private lemma u_3_3 : u 3 3 = 70080 := by
  rw [u_eq_pRow 3 3 (by norm_num) (by norm_num)]
  decide +kernel

/-! ### Bernoulli number values

B_14 = 7/6
B_26 = 8553103/6
B_38 = 2929993913841559/6
-/

def bNext (l : List ℚ) : ℚ :=
  1 - ∑ k ∈ range l.length, (l.length.choose k : ℚ) / (l.length - k + 1) * l.getD k 0

def bTab : ℕ → List ℚ
  | 0 => []
  | n + 1 => bTab n ++ [bNext (bTab n)]

theorem bTab_eq (n : ℕ) : bTab n = (List.range n).map bernoulli' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bTab, List.range_succ, List.map_append, ih]
    simp only [List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
    rw [bernoulli'_def, bNext, List.length_map, List.length_range]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [List.getD_eq_getElem?_getD, hk]

theorem bernoulli'_eq_tab (n : ℕ) : bernoulli' n = (bTab (n + 1)).getD n 0 := by
  rw [bTab_eq]; simp

/-- B_14 = 7/6 -/
private lemma bernoulli_14 : bernoulli 14 = 7 / 6 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_eq_tab]
  decide +kernel

/-- B_26 = 8553103/6 -/
private lemma bernoulli_26 : bernoulli 26 = 8553103 / 6 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_eq_tab]
  decide +kernel

/-- B_38 = 2929993913841559/6 -/
private lemma bernoulli_38 : bernoulli 38 = 2929993913841559 / 6 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_eq_tab]
  decide +kernel

/-- Ramanujan's claim (6.4.3) at one value of `s`. -/
def ramanujanClaim (s : ℕ) : Prop :=
  bernoulli (12 * s + 2) / (24 * (s : ℚ) + 4) * (u s s : ℚ) =
    ∑ k ∈ Finset.range s,
      (ArithmeticFunction.sigma (12 * s + 1) (k + 1) : ℚ) * (u s k : ℚ)

/-! ### Sigma helper lemmas -/

/-- σ_13(1) = 1 -/
private lemma sigma_13_1 : ↑(ArithmeticFunction.sigma 13 1) = (1 : ℚ) := by
  rfl

/-- σ_25(1) = 1 -/
private lemma sigma_25_1 : ↑(ArithmeticFunction.sigma 25 1) = (1 : ℚ) := by
  rfl

/-- σ_25(2) = 1 + 2^25 = 33554433 -/
private lemma sigma_25_2 : ↑(ArithmeticFunction.sigma 25 2) = (33554433 : ℚ) := by
  rfl

/-- σ_37(1) = 1 -/
private lemma sigma_37_1 : ↑(ArithmeticFunction.sigma 37 1) = (1 : ℚ) := by
  rfl

/-- σ_37(2) = 1 + 2^37 -/
private lemma sigma_37_2 : ↑(ArithmeticFunction.sigma 37 2) = (137438953473 : ℚ) := by
  rfl

/-- σ_37(3) = 1 + 3^37 -/
private lemma sigma_37_3 : ↑(ArithmeticFunction.sigma 37 3) = (450283905890997364 : ℚ) := by
  rfl

/-- Entry 6.4.2 exactly as printed: (6.4.3) for every positive integer `s`.
Andrews–Berndt show this is false; see `entry_6_4_2_literal_false`. -/
def literalStatement : Prop := ∀ s : ℕ, 0 < s → ramanujanClaim s

/-- **Entry 6.4.2**, as Andrews–Berndt record it on printed p. 194:
(6.4.3) holds at `s = 1` — this is (6.4.4) — and fails at `s = 2` and `s = 3`. -/
theorem entry_6_4_2 :
    ramanujanClaim 1 ∧ ¬ ramanujanClaim 2 ∧ ¬ ramanujanClaim 3 := by
  constructor
  · -- ramanujanClaim 1: B_14/28 * u(1,1) = σ_13(1) * u(1,0)
    -- LHS = (7/6)/28 * 24 = 1, RHS = 1 * 1 = 1
    unfold ramanujanClaim
    rw [bernoulli_14, u_1_1]
    simp [Finset.sum_range_succ]
    rw [u_0_1]
    norm_num
  · constructor
    · -- ¬ ramanujanClaim 2
      unfold ramanujanClaim
      rw [bernoulli_26, u_2_2]
      simp [Finset.sum_range_succ]
      rw [u_1_2, u_0_2, sigma_25_2]
      norm_num
    · -- ¬ ramanujanClaim 3
      unfold ramanujanClaim
      rw [bernoulli_38, u_3_3]
      simp [Finset.sum_range_succ]
      rw [u_2_3, u_1_3, u_0_3, sigma_37_2, sigma_37_3]
      norm_num

/-- The printed claim is false. -/
theorem entry_6_4_2_literal_false : ¬ literalStatement :=
  fun h => entry_6_4_2.2.1 (h 2 (by norm_num))

/-! ## Retained: not Entry 6.4.2

`p(11n+6) ≡ 0 (mod 11)` is one of the examples in the discussion of
Entry 6.4.1 on printed p. 193.  It is true and proved, and it is kept here
because nothing else in the tree depends on its location.  It is **not**
Entry 6.4.2. -/

open RNotes.PartIII.Basic
open RNotes.PartIII.Basic.Partition

/-- Ramanujan's congruence `p(11n+6) ≡ 0 (mod 11)`. -/
theorem ramanujan_mod_eleven_congruence
    (n : ℕ) :
    partition (11 * n + 6) ≡ 0 [MOD 11] := by
  have h := RNotesQseries.Pending.Hirschhorn11.ramanujan_11_dvd_p_11n_plus_6 n
  rw [partition]
  rw [Nat.ModEq]
  exact Nat.dvd_iff_mod_eq_zero.mp h

end RNotes.PartIII.Chapter06.Entry_6_4_2


