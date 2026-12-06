-- Prove2me | Definitions.hex_82.hex_ec.Def_RNotesQseries_Chapter01
-- name    : RNotesQseries_Chapter01
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:39:00.8414+00:00
-- url     : https://prove2.me/theorems/82ecc502-3a96-5b47-9208-c4c6cc282491
-- title:
--   q-series library module Chapter01 (rnote support copy)
-- statement:
--   Support module `Chapter01` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 23 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter01 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_1d.hex_7e.Def_RNotesQseries_Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 1: Introduction

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 1.)

Most of the introductory material—partitions, triangular numbers,
the q-Pochhammer symbol—lives in `RNotesQseries.Basic`.
This file collects any chapter-specific lemmas that are too lightweight
to belong in `Basic.lean` but that the introduction relies on.

Currently empty; populated as we work through Chapter 1.
-/

namespace RNotesQseries
namespace Ch01

/-- The partition function `p(n)` (Chan Def 1.1, Eq 1.8). -/
def partitionCount (n : Nat) : Nat := Fintype.card (Nat.Partition n)

/-- The generalized pentagonal number `k(3k-1)/2`. -/
def pentagonalLower (k : Nat) : Nat := k * (3 * k - 1) / 2

/-- The generalized pentagonal number `k(3k+1)/2`. -/
def pentagonalUpper (k : Nat) : Nat := k * (3 * k + 1) / 2

/-- One Euler pentagonal recurrence step, evaluated from a table of earlier values. -/
private def partitionCountRecFrom (values : List Nat) (n : Nat) : Nat :=
  let term (j : Nat) : Int :=
    let k := j + 1
    let subtotal : Nat :=
      (if pentagonalLower k ≤ n then values.getD (n - pentagonalLower k) 0 else 0) +
      (if pentagonalUpper k ≤ n then values.getD (n - pentagonalUpper k) 0 else 0)
    if k % 2 = 1 then (subtotal : Int) else -((subtotal : Int))
  Int.toNat ((Finset.range n).sum term)

/-- Table of values produced by Euler's pentagonal recurrence through index `n`. -/
private def partitionCountRecTable : Nat → List Nat
  | 0 => [1]
  | Nat.succ n =>
      let previous := partitionCountRecTable n
      previous ++ [partitionCountRecFrom previous (n + 1)]

/-- Pentagonal recurrence value at `n`, computed from the finite table of earlier values. -/
def partitionCountRec (n : Nat) : Nat :=
  (partitionCountRecTable n).getD n 0

/-- `p(0) = 1`. -/
theorem partitionCount_zero : partitionCount 0 = 1 := by
  simp [partitionCount]

/-- `p(1) = 1`. -/
theorem partitionCount_one : partitionCount 1 = 1 := by
  simp [partitionCount]

/-! ## Euler's pentagonal recurrence

Euler's identity `(∑ₙ p(n) qⁿ) · ∏_{i ≥ 1} (1 - qⁱ) = 1` and the pentagonal number theorem
`∏_{i ≥ 1} (1 - qⁱ) = ∑_{k ∈ ℤ} (-1)ᵏ q^{k(3k-1)/2}` (both available in Mathlib) give, on comparing
the coefficients of `qⁿ` for `n ≥ 1`,

  `p(n) = ∑_{k ≥ 1} (-1)^{k+1} (p(n - k(3k-1)/2) + p(n - k(3k+1)/2))`,

where terms with a negative argument are omitted. `partitionCountRec` evaluates exactly this
recurrence from the table of earlier values, so it agrees with `partitionCount` for every `n`
(`partitionCountRec_eq_partitionCount`). The concrete values `p(2), …, p(11)` below (and
`p(12), …` in the companion files) then follow by evaluating `partitionCountRec`, without
enumerating partitions. -/

section EulerRecurrence

open scoped PowerSeries.WithPiTopology

/-- The lower generalized pentagonal number `k(3k-1)/2` is Mathlib's `pentagonal k`. -/
theorem pentagonalLower_eq_pentagonal (k : Nat) : pentagonalLower k = pentagonal (k : ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  · have h : ((k * (3 * k - 1) / 2 : Nat) : ℤ) = (k : ℤ) * (3 * k - 1) / 2 := by
      simp [Int.natCast_ediv, Nat.cast_sub (by omega : 1 ≤ 3 * k)]
    rw [pentagonal_def, ← h, Int.toNat_natCast]
    rfl

/-- The upper generalized pentagonal number `k(3k+1)/2` is Mathlib's `pentagonal (-k)`. -/
theorem pentagonalUpper_eq_pentagonal (k : Nat) :
    pentagonalUpper k = pentagonal (-(k : ℤ)) := by
  have h : ((k * (3 * k + 1) / 2 : Nat) : ℤ) = (k : ℤ) * (3 * k + 1) / 2 := by
    simp [Int.natCast_ediv]
  rw [pentagonal_neg, ← h, Int.toNat_natCast]
  rfl

private theorem le_pentagonalLower (k : Nat) : k ≤ pentagonalLower k := by
  unfold pentagonalLower
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    exact Nat.mul_le_mul le_rfl (by omega)

private theorem pentagonalLower_le_pentagonalUpper (k : Nat) :
    pentagonalLower k ≤ pentagonalUpper k := by
  unfold pentagonalLower pentagonalUpper
  exact Nat.div_le_div_right (Nat.mul_le_mul le_rfl (by omega))

/-- **Euler's identity** `(∑ₙ p(n) qⁿ) · ∏_{i ≥ 1} (1 - qⁱ) = 1` in `ℤ⟦X⟧`, with the product
written as Mathlib's `PowerSeries.pentagonalSeries` (the pentagonal number theorem
`PowerSeries.WithPiTopology.hasProd_one_sub_X_pow`).

Proof: Mathlib's generating function for restricted partitions, with the trivial restriction,
writes `∑ p(n) Xⁿ` as the product of the geometric series `∑_j X^{ij}`; the pentagonal number
theorem writes `pentagonalSeries` as the product of the factors `1 - Xⁱ`; factor by factor the two
products multiply to `1`. -/
theorem partitionSeries_mul_pentagonalSeries :
    (PowerSeries.mk fun n => (partitionCount n : ℤ)) * PowerSeries.pentagonalSeries ℤ = 1 := by
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have hmk : (PowerSeries.mk fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) =
      PowerSeries.mk fun n => (partitionCount n : ℤ) := by
    ext n
    simp [Nat.Partition.restricted, partitionCount]
  rw [hmk] at h1
  refine (h1.mul (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)).unique ?_
  convert hasProd_one using 1
  funext i
  simp only [↓reduceIte, pow_mul]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

/-- For `k ≤ m`, the `k`-th coefficient of `∏ (1 - qⁱ)` as a finite signed count of pentagonal
hits, indexed as in `partitionCountRecFrom`: `1` at `k = 0`, and `(-1)^(j+1)` when `k` is
`pentagonalLower (j+1)` or `pentagonalUpper (j+1)`. Uses injectivity of `pentagonal : ℤ → ℕ`
and `j + 1 ≤ pentagonalLower (j + 1) ≤ pentagonalUpper (j + 1)`. -/
private theorem coeff_pentagonalSeries_eq_sum {m k : Nat} (hk : k ≤ m) :
    PowerSeries.coeff k (PowerSeries.pentagonalSeries ℤ) =
      (if k = 0 then 1 else 0) +
      ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (j + 1) *
        ((if k = pentagonalLower (j + 1) then 1 else 0) +
          (if k = pentagonalUpper (j + 1) then 1 else 0)) := by
  have hp0 : pentagonal 0 = 0 := rfl
  by_cases h : ∃ t : ℤ, pentagonal t = k
  · obtain ⟨t, rfl⟩ := h
    have h0 : pentagonal t = 0 ↔ t = 0 := by rw [← hp0, pentagonal_inj]
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    simp only [pentagonalLower_eq_pentagonal, pentagonalUpper_eq_pentagonal, pentagonal_inj, h0]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · obtain ⟨j0, rfl⟩ : ∃ j0 : Nat, t = -((j0 + 1 : Nat) : ℤ) :=
        ⟨(-t - 1).toNat, by
          have := Int.toNat_of_nonneg (show 0 ≤ -t - 1 by omega)
          push_cast; omega⟩
      have hj0 : j0 < m := by
        have := le_pentagonalLower (j0 + 1)
        have := pentagonalLower_le_pentagonalUpper (j0 + 1)
        rw [← pentagonalUpper_eq_pentagonal] at hk
        omega
      have hsum : ∀ j ∈ Finset.range m, (-1 : ℤ) ^ (j + 1) *
          ((if -((j0 + 1 : Nat) : ℤ) = ((j + 1 : Nat) : ℤ) then 1 else 0) +
            (if -((j0 + 1 : Nat) : ℤ) = -((j + 1 : Nat) : ℤ) then 1 else 0)) =
          if j = j0 then (-1 : ℤ) ^ (j0 + 1) else 0 := by
        intro j _
        split_ifs <;> first | omega | (subst_vars; ring)
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      rw [if_neg (show -((j0 + 1 : Nat) : ℤ) ≠ 0 by omega), Finset.sum_congr rfl hsum]
      simp [hj0]
    · rw [if_pos rfl, Finset.sum_eq_zero]
      · simp
      · intro j _
        split_ifs <;> omega
    · obtain ⟨j0, rfl⟩ : ∃ j0 : Nat, t = ((j0 + 1 : Nat) : ℤ) :=
        ⟨(t - 1).toNat, by
          have := Int.toNat_of_nonneg (show 0 ≤ t - 1 by omega)
          push_cast; omega⟩
      have hj0 : j0 < m := by
        have := le_pentagonalLower (j0 + 1)
        rw [← pentagonalLower_eq_pentagonal] at hk
        omega
      have hsum : ∀ j ∈ Finset.range m, (-1 : ℤ) ^ (j + 1) *
          ((if ((j0 + 1 : Nat) : ℤ) = ((j + 1 : Nat) : ℤ) then 1 else 0) +
            (if ((j0 + 1 : Nat) : ℤ) = -((j + 1 : Nat) : ℤ) then 1 else 0)) =
          if j = j0 then (-1 : ℤ) ^ (j0 + 1) else 0 := by
        intro j _
        split_ifs <;> first | omega | (subst_vars; ring)
      rw [Int.natAbs_natCast]
      rw [if_neg (show ((j0 + 1 : Nat) : ℤ) ≠ 0 by omega), Finset.sum_congr rfl hsum]
      simp [hj0]
  · simp only [not_exists] at h
    have hk' : k ∉ Set.range pentagonal := by simpa using h
    rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hk']
    have hk0 : k ≠ 0 := fun hk0 => h 0 (hp0.trans hk0.symm)
    rw [if_neg hk0, zero_add]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun e => h ((j + 1 : Nat) : ℤ) (by rw [e, pentagonalLower_eq_pentagonal])),
      if_neg (fun e => h (-((j + 1 : Nat) : ℤ)) (by rw [e, pentagonalUpper_eq_pentagonal]))]
    ring

/-- **Euler's pentagonal recurrence** for the partition function: for `n ≥ 1`,
`p(n) = ∑_{j < n} (-1)^j (p(n - ω(j+1)) + p(n - ω'(j+1)))` with `ω(k) = k(3k-1)/2`
(`pentagonalLower`) and `ω'(k) = k(3k+1)/2` (`pentagonalUpper`), terms with `ω(j+1) > n`
(resp. `ω'(j+1) > n`) omitted. It is the coefficient of `qⁿ` in
`partitionSeries_mul_pentagonalSeries`, after the pentagonal coefficients are read off by
`coeff_pentagonalSeries_eq_sum`. -/
theorem partitionCount_pentagonal_recurrence {n : Nat} (hn : 1 ≤ n) :
    (partitionCount n : ℤ) =
      ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j *
        ((if pentagonalLower (j + 1) ≤ n then (partitionCount (n - pentagonalLower (j + 1)) : ℤ)
            else 0) +
          (if pentagonalUpper (j + 1) ≤ n then (partitionCount (n - pentagonalUpper (j + 1)) : ℤ)
            else 0)) := by
  have h := congrArg (PowerSeries.coeff n) partitionSeries_mul_pentagonalSeries
  rw [mul_comm, PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (show n ≠ 0 by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [PowerSeries.coeff_mk] at h
  have hexp : ∀ k ∈ Finset.range n.succ,
      PowerSeries.coeff k (PowerSeries.pentagonalSeries ℤ) * (partitionCount (n - k) : ℤ) =
        (if k = 0 then (partitionCount (n - k) : ℤ) else 0) +
        ∑ j ∈ Finset.range n, (-1 : ℤ) ^ (j + 1) *
          ((if k = pentagonalLower (j + 1) then (partitionCount (n - k) : ℤ) else 0) +
            (if k = pentagonalUpper (j + 1) then (partitionCount (n - k) : ℤ) else 0)) := by
    intro k hk
    rw [coeff_pentagonalSeries_eq_sum (m := n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      add_mul, Finset.sum_mul]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_comm] at h
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_succ_iff, Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_succ,
    mul_neg_one, neg_mul, Finset.sum_neg_distrib] at h
  linarith

/-- Reading the table `[p(0), …, p(n)]` at an index `i ≤ n`. -/
private theorem getD_map_range_partitionCount {n i : Nat} (hi : i ≤ n) :
    ((List.range (n + 1)).map partitionCount).getD i 0 = partitionCount i := by
  simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hi]

/-- One step of `partitionCountRecFrom`, fed the true values `p(0), …, p(n)`, returns `p(n+1)`:
this is `partitionCount_pentagonal_recurrence` at `n + 1`. -/
private theorem partitionCountRecFrom_map_range (n : Nat) :
    partitionCountRecFrom ((List.range (n + 1)).map partitionCount) (n + 1) =
      partitionCount (n + 1) := by
  unfold partitionCountRecFrom
  try simp only
  rw [← Int.toNat_natCast (partitionCount (n + 1)),
    partitionCount_pentagonal_recurrence (n := n + 1) (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hL := le_pentagonalLower (j + 1)
  have hU := pentagonalLower_le_pentagonalUpper (j + 1)
  have hsign : (-1 : ℤ) ^ j = if (j + 1) % 2 = 1 then 1 else -1 := by
    split_ifs with hj
    · exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    · exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
  rw [getD_map_range_partitionCount (show n + 1 - pentagonalLower (j + 1) ≤ n by omega),
    getD_map_range_partitionCount (show n + 1 - pentagonalUpper (j + 1) ≤ n by omega), hsign]
  split_ifs <;> push_cast <;> ring

/-- The recurrence table holds exactly the true values: `partitionCountRecTable n` is
`[p(0), p(1), …, p(n)]`. -/
private theorem partitionCountRecTable_eq (n : Nat) :
    partitionCountRecTable n = (List.range (n + 1)).map partitionCount := by
  induction n with
  | zero =>
    show [1] = [partitionCount 0]
    rw [partitionCount_zero]
  | succ n ih =>
    rw [show partitionCountRecTable (n + 1) =
        partitionCountRecTable n ++
          [partitionCountRecFrom (partitionCountRecTable n) (n + 1)] from rfl,
      ih, partitionCountRecFrom_map_range]
    simp [List.range_succ]

/-- **The pentagonal recurrence computes the partition function**: `partitionCountRec n = p(n)`
for every `n`.

`partitionCountRec` builds the table `[p(0), …, p(n)]` by Euler's pentagonal recurrence
(`partitionCount_pentagonal_recurrence`, a consequence of Euler's identity and the pentagonal
number theorem). Since `partitionCountRec` is a small computable function, any concrete value
`p(n) = v` follows from this theorem by evaluating `partitionCountRec n`. -/
theorem partitionCountRec_eq_partitionCount (n : Nat) :
    partitionCountRec n = partitionCount n := by
  rw [partitionCountRec, partitionCountRecTable_eq, getD_map_range_partitionCount le_rfl]

end EulerRecurrence

/-- `p(2) = 2`. -/
theorem partitionCount_two : partitionCount 2 = 2 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

/-- `p(3) = 3`. -/
theorem partitionCount_three : partitionCount 3 = 3 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

/-- `p(4) = 5` (Chan Example 1.1). -/
theorem partitionCount_four : partitionCount 4 = 5 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

/-- `p(5) = 7`. -/
theorem partitionCount_five : partitionCount 5 = 7 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide





































section CommRing

variable {R : Type*} [CommRing R]











end CommRing

end Ch01
end RNotesQseries


