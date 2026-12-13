-- Prove2me | Definitions.hex_9c.hex_e2.Def_DSubmissionAdaptiveNativeMiddleLayer
-- name    : DSubmissionAdaptiveNativeMiddleLayer
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:40:13.442122+00:00
-- url     : https://prove2.me/theorems/9ce205f5-467a-5236-8a9c-eb761393b48d
-- title:
--   D module Submission.AdaptiveNative.MiddleLayer
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.Card

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Middle-layer evaluation of a product of commuting operators

The two subset sums act on arbitrary independent inputs in a left module over
an associative ring. In particular the ring can consist of linear endomorphisms.
A down path and an up path omit the queries of their common injection
subset. Restore the omitted product from each family at that injection.
The correction is a square when both passes use the same queries, and is
the identity when ascent uses inverse queries. Integer weights allow the
traversals to return the result scaled by `(t!)²`.
-/

namespace AdaptiveDFT.MiddleLayer

open Finset

variable {ι R : Type*} [DecidableEq ι] [Ring R]
variable (Q : ι → R) (hc : ∀ i j, Commute (Q i) (Q j))

/-- Product over a set of queries, independent of the multiplication order. -/
def word (S : Finset ι) : R := S.noncommProd Q (fun i _ j _ _ => hc i j)

omit [DecidableEq ι] in
/-- The correction product can be assembled directly from the individual squares. -/
theorem word_square (S : Finset ι) :
    word Q hc S * word Q hc S =
      word (fun i => Q i * Q i) (fun i j => ((hc i j).mul_right (hc i j)).mul_left
        ((hc i j).mul_right (hc i j))) S := by
  symm
  have h : (S : Set ι).Pairwise (fun i j => Commute (Q i) (Q j)) := fun i _ j _ _ => hc i j
  exact Finset.noncommProd_mul_distrib Q Q h h h

theorem word_union {S T : Finset ι} (h : Disjoint S T) :
    word Q hc (S ∪ T) = word Q hc S * word Q hc T :=
  Finset.noncommProd_union_of_disjoint h Q _

theorem word_involution (hi : ∀ i, Q i * Q i = 1) (S : Finset ι) :
    word Q hc S * word Q hc S = 1 := by
  induction S using Finset.induction_on with
  | empty => exact one_mul 1
  | @insert i S h ih =>
    have comm : Commute (Q i) (word Q hc S) :=
      S.noncommProd_commute Q _ (Q i) (fun j _ => hc i j)
    have hins : word Q hc (insert i S) = Q i * word Q hc S :=
      Finset.noncommProd_insert_of_notMem S i Q _ h
    rw [hins, mul_assoc, ← comm.left_comm, ← mul_assoc, hi, one_mul, ih]

theorem restore_common (P : ι → R) (hp : ∀ i j, Commute (P i) (P j)) {S T U : Finset ι}
    (hS : U ⊆ S) (hT : U ⊆ T) :
    word P hp (T \ U) * ((word P hp U * word Q hc U) * word Q hc (S \ U)) =
      word P hp T * word Q hc S := by
  have hleft : word P hp (T \ U) * word P hp U = word P hp T := by
    rw [← word_union P hp Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hT]
  have hright : word Q hc U * word Q hc (S \ U) = word Q hc S := by
    rw [← word_union Q hc Finset.disjoint_sdiff, Finset.union_comm, Finset.sdiff_union_of_subset hS]
  simp only [← hleft, ← hright, mul_assoc]

variable {E : Type*} [AddCommGroup E] [Module R E]

/-- The full descending sum at a subset `U`. Only the indicated layer of `x` is read. -/
def descend [Fintype ι] (t : ℕ) (x : Finset ι → E) (U : Finset ι) : E :=
  ∑ S ∈ (univ : Finset ι).powersetCard t,
    if U ⊆ S then word Q hc (S \ U) • x S else 0

/-- At the top of the descending pass, each table entry is its original input. -/
theorem descend_top [Fintype ι] (t : ℕ) (x : Finset ι → E) (U : Finset ι) (hU : U.card = t) :
    descend Q hc t x U = x U := by
  unfold descend
  rw [Finset.sum_eq_single_of_mem U (mem_powersetCard.mpr ⟨subset_univ _, hU⟩)]
  · simp only [subset_refl, ↓reduceIte, sdiff_self]
    exact one_smul R _
  · intro S hS hne
    apply if_neg
    intro h
    exact hne (Finset.eq_of_subset_of_card_le h (by rw [(mem_powersetCard.mp hS).2, hU])).symm

/-- One descending pencil step, with its multiplicity retained as a natural scalar. -/
theorem descend_step [Fintype ι] (t : ℕ) (x : Finset ι → E) (U : Finset ι) :
    ∑ j ∈ Uᶜ, Q j • descend Q hc t x (insert j U) = (t - U.card) • descend Q hc t x U := by
  unfold descend
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  by_cases hUS : U ⊆ S
  · have hfilter : Uᶜ.filter (· ∈ S) = S \ U := by
      ext j
      simp [and_comm]
    calc
      _ = ∑ _j ∈ Uᶜ.filter (· ∈ S), word Q hc (S \ U) • x S := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases hjS : j ∈ S
        · have hin : j ∈ S \ U := Finset.mem_sdiff.mpr ⟨hjS, Finset.mem_compl.mp hj⟩
          have he : Q j * word Q hc ((S \ U).erase j) = word Q hc (S \ U) :=
            Finset.mul_noncommProd_erase _ hin Q _
          simp only [Finset.insert_subset_iff, hUS, hjS, and_self, ↓reduceIte,
            Finset.sdiff_insert, ← mul_smul, he]
        · simp [Finset.insert_subset_iff, hjS]
      _ = _ := by rw [hfilter, Finset.sum_const, Finset.card_sdiff_of_subset hUS,
                       (mem_powersetCard.mp hS).2]; simp [hUS]
  · simp [Finset.insert_subset_iff, hUS]

/-- The factorial multiplicity of paths from one injection `v` to a strict superset `T`. -/
theorem path_step {U T : Finset ι} (h : U ⊂ T) (v : E) :
    ∑ j ∈ T \ U, Q j • ((T.erase j \ U).card.factorial • (word Q hc (T.erase j \ U) • v)) =
      (T \ U).card.factorial • (word Q hc (T \ U) • v) := by
  have hp : 0 < (T \ U).card := by
    rw [Finset.card_sdiff_of_subset h.le]
    exact Nat.sub_pos_of_lt (Finset.card_lt_card h)
  calc
    _ = ∑ _j ∈ T \ U, ((T \ U).card - 1).factorial • (word Q hc (T \ U) • v) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have he : Q j * word Q hc ((T \ U).erase j) = word Q hc (T \ U) :=
        Finset.mul_noncommProd_erase _ hj Q _
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hj, smul_comm (Q j), ← mul_smul, he]
    _ = _ := by
      rw [Finset.sum_const, ← mul_smul]
      have hf := Nat.factorial_succ ((T \ U).card - 1)
      rw [Nat.sub_add_cancel hp] at hf
      rw [hf]

/-- Propagation of arbitrary injections through the increasing subset levels. -/
def propagate (injection : Finset ι → E) (T : Finset ι) : E :=
  ∑ U ∈ T.powerset, (T \ U).card.factorial • (word Q hc (T \ U) • injection U)

/-- The closed path sum is implemented by one injection and the immediately lower layer. -/
theorem propagate_step (injection : Finset ι → E) (T : Finset ι) :
    propagate Q hc injection T = injection T + ∑ j ∈ T, Q j • propagate Q hc injection (T.erase j) := by
  unfold propagate
  rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T)]
  have self : (T \ T).card.factorial • (word Q hc (T \ T) • injection T) = injection T := by
    rw [sdiff_self]
    change (1 : ℕ) • ((1 : R) • injection T) = injection T
    simp
  rw [self]
  congr 1
  symm
  calc
    _ = ∑ j ∈ T, ∑ U ∈ T.powerset.erase T, if j ∉ U then
          Q j • ((T.erase j \ U).card.factorial • (word Q hc (T.erase j \ U) • injection U))
        else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have he : (T.erase j).powerset = (T.powerset.erase T).filter (j ∉ ·) := by
        ext U
        simp only [mem_powerset, subset_erase, mem_filter, mem_erase]
        grind
      rw [Finset.smul_sum, he, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hproper : U ⊂ T := lt_of_le_of_ne (mem_powerset.mp (mem_erase.mp hU).2) (mem_erase.mp hU).1
      rw [← Finset.sum_filter]
      have he : T.filter (· ∉ U) = T \ U := by ext; simp
      rw [he, path_step Q hc hproper]

/-- Ascending Möbius sum from a table indexed by subsets. -/
def ascend (a : Finset ι → E) (T : Finset ι) : E :=
  ∑ U ∈ T.powerset, ((-1 : ℤ) ^ U.card) • (word Q hc (T \ U) • a U)

/-- Restore the queries omitted by the downward and upward paths through a row. -/
def correctBetween (P : ι → R) (hp : ∀ i j, Commute (P i) (P j))
    (a : Finset ι → E) (U : Finset ι) : E :=
  (word P hp U * word Q hc U) • a U

/-- With the same queries in both directions, the correction is a square. -/
def squareCorrect (a : Finset ι → E) : Finset ι → E := correctBetween Q hc Q hc a

theorem squareCorrect_of_involution (hi : ∀ i, Q i * Q i = 1) (a : Finset ι → E) :
    squareCorrect Q hc a = a := by
  funext U
  rw [squareCorrect, correctBetween, word_involution Q hc hi, one_smul]

theorem column_sum (P : ι → R) (hp : ∀ i j, Commute (P i) (P j)) (S T : Finset ι) (v : E) :
    (∑ U ∈ T.powerset, ((-1 : ℤ) ^ U.card) •
      (word P hp (T \ U) • correctBetween Q hc P hp
        (fun V => if V ⊆ S then word Q hc (S \ V) • v else 0) U)) =
      if T ∩ S = ∅ then (word P hp T * word Q hc S) • v else 0 := by
  have hf : T.powerset.filter (· ⊆ S) = (T ∩ S).powerset := by
    ext U
    simp only [mem_filter, mem_powerset]
    exact subset_inter_iff.symm
  calc
    _ = ∑ U ∈ T.powerset.filter (· ⊆ S), ((-1 : ℤ) ^ U.card) •
        ((word P hp T * word Q hc S) • v) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U hU => ?_
      by_cases hs : U ⊆ S
      · rw [← restore_common Q hc P hp hs (mem_powerset.mp hU)]
        simp only [correctBetween, if_pos hs, mul_smul]
      · simp [correctBetween, hs]
    _ = _ := by
      rw [hf, ← Finset.sum_smul, Finset.sum_powerset_neg_one_pow_card]
      split <;> simp

/-- Correcting the omitted queries isolates the disjoint input rows. -/
theorem ascend_descend_between [Fintype ι] (P : ι → R) (hp : ∀ i j, Commute (P i) (P j)) (t : ℕ)
    (x : Finset ι → E) (T : Finset ι) :
    ascend P hp (correctBetween Q hc P hp (descend Q hc t x)) T =
      ∑ S ∈ (univ : Finset ι).powersetCard t,
        if T ∩ S = ∅ then (word P hp T * word Q hc S) • x S else 0 := by
  unfold ascend correctBetween descend
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => column_sum Q hc P hp S T (x S)

/-- With the square correction, each output sums exactly the disjoint input rows. -/
theorem ascend_descend_with_squares [Fintype ι] (t : ℕ)
    (x : Finset ι → E) (T : Finset ι) :
    ascend Q hc (squareCorrect Q hc (descend Q hc t x)) T =
      ∑ S ∈ (univ : Finset ι).powersetCard t,
        if T ∩ S = ∅ then (word Q hc T * word Q hc S) • x S else 0 :=
  ascend_descend_between Q hc Q hc t x T

/-- The correction can be omitted for involutions. -/
theorem ascend_descend [Fintype ι] (hi : ∀ i, Q i * Q i = 1) (t : ℕ)
    (x : Finset ι → E) (T : Finset ι) :
    ascend Q hc (descend Q hc t x) T = ∑ S ∈ (univ : Finset ι).powersetCard t,
      if T ∩ S = ∅ then (word Q hc T * word Q hc S) • x S else 0 := by
  simpa only [squareCorrect_of_involution Q hc hi] using
    ascend_descend_with_squares Q hc t x T

/-- On the middle layer there is a unique surviving row, the complement of `T`. -/
theorem middle_layer_between [Fintype ι] (P : ι → R) (hp : ∀ i j, Commute (P i) (P j)) (t : ℕ)
    (hcard : Fintype.card ι = 2*t) (x : Finset ι → E) (T : Finset ι) (hT : T.card = t) :
    ascend P hp (correctBetween Q hc P hp (descend Q hc t x)) T =
      (word P hp T * word Q hc Tᶜ) • x Tᶜ := by
  have hcompl : Tᶜ.card = t := by rw [Finset.card_compl, hcard, hT]; omega
  rw [ascend_descend_between Q hc, Finset.sum_eq_single_of_mem Tᶜ
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcompl⟩)]
  · have hdisj : Disjoint T Tᶜ := disjoint_compl_right
    rw [if_pos (Finset.disjoint_iff_inter_eq_empty.mp hdisj)]
  · intro S hS hne
    apply if_neg
    intro h
    apply hne
    apply Finset.eq_of_subset_of_card_le
    · intro i hiS
      apply Finset.mem_compl.mpr
      intro hiT
      have hmem : i ∈ T ∩ S := Finset.mem_inter.mpr ⟨hiT, hiS⟩
      simp [h] at hmem
    · rw [hcompl, (Finset.mem_powersetCard.mp hS).2]

/-- Use one query family for both traversals, with a square correction. -/
theorem middle_layer_with_squares [Fintype ι] (t : ℕ)
    (hcard : Fintype.card ι = 2*t) (x : Finset ι → E) (T : Finset ι) (hT : T.card = t) :
    ascend Q hc (squareCorrect Q hc (descend Q hc t x)) T = word Q hc univ • x Tᶜ := by
  unfold squareCorrect
  rw [middle_layer_between Q hc Q hc t hcard x T hT, ← word_union Q hc disjoint_compl_right]
  simp

/-- Middle-layer specialization to commuting involutions. -/
theorem middle_layer [Fintype ι] (hi : ∀ i, Q i * Q i = 1) (t : ℕ)
    (hcard : Fintype.card ι = 2*t) (x : Finset ι → E) (T : Finset ι) (hT : T.card = t) :
    ascend Q hc (descend Q hc t x) T = word Q hc univ • x Tᶜ := by
  simpa only [squareCorrect_of_involution Q hc hi] using
    middle_layer_with_squares Q hc t hcard x T hT

/-- The descending values produced without dividing by the number of predecessors. -/
def rawDescend [Fintype ι] (t : ℕ) (x : Finset ι → E) (U : Finset ι) : E :=
  (t - U.card).factorial • descend Q hc t x U

theorem rawDescend_top [Fintype ι] (t : ℕ) (x : Finset ι → E) (U : Finset ι) (hU : U.card = t) :
    rawDescend Q hc t x U = x U := by
  rw [rawDescend, descend_top Q hc t x U hU, hU, Nat.sub_self, Nat.factorial_zero, one_smul]

/-- Each undivided descending update is a sum of single-query images. -/
theorem rawDescend_step [Fintype ι] (t : ℕ) (x : Finset ι → E) (U : Finset ι) (hU : U.card < t) :
    rawDescend Q hc t x U = ∑ j ∈ Uᶜ, Q j • rawDescend Q hc t x (insert j U) := by
  unfold rawDescend
  have hsucc : (t - (U.card + 1)) + 1 = t - U.card := by omega
  calc
    _ = (t - (U.card + 1)).factorial • ((t - U.card) • descend Q hc t x U) := by
      rw [← mul_smul, Nat.mul_comm, ← hsucc, Nat.factorial_succ]
    _ = _ := by
      rw [← descend_step, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj), smul_comm]

/-- Integer injection for the upward traversal, using the integer falling factorial. -/
def integerInjection [Fintype ι] (t : ℕ) (x : Finset ι → E) (U : Finset ι) : E :=
  ((-1 : ℤ)^U.card) • ((t.descFactorial U.card)^2 • rawDescend Q hc t x U)

/-- Integer injection between two query families. -/
def integerInjectionBetween [Fintype ι] (P : ι → R) (hp : ∀ i j, Commute (P i) (P j))
    (t : ℕ) (x : Finset ι → E) (U : Finset ι) : E :=
  ((-1 : ℤ)^U.card) • ((t.descFactorial U.card)^2 •
    correctBetween Q hc P hp (rawDescend Q hc t x) U)

/-- Specialization of the integer injection to one query family. -/
def integerInjectionWithSquares [Fintype ι] (t : ℕ) (x : Finset ι → E) : Finset ι → E :=
  integerInjectionBetween Q hc Q hc t x

/-- Each family can be evaluated by its own adjacent-layer traversal. -/
theorem middle_layer_integer_between [Fintype ι] (P : ι → R) (hp : ∀ i j, Commute (P i) (P j))
    (t : ℕ)
    (hcard : Fintype.card ι = 2*t) (x : Finset ι → E) (T : Finset ι) (hT : T.card = t) :
    propagate P hp (integerInjectionBetween Q hc P hp t x) T =
      t.factorial^2 • ((word P hp T * word Q hc Tᶜ) • x Tᶜ) := by
  rw [← middle_layer_between Q hc P hp t hcard x T hT]
  unfold propagate integerInjectionBetween rawDescend ascend correctBetween
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hu := Finset.mem_powerset.mp hU
  have hle : U.card ≤ t := hT ▸ Finset.card_le_card hu
  rw [Finset.card_sdiff_of_subset hu, hT]
  let n := (t - U.card).factorial
  let d := t.descFactorial U.card
  let z := (-1 : ℤ)^U.card
  let w := word P hp (T \ U)
  let s := word P hp U * word Q hc U
  change n • (w • (z • (d^2 • (s • (n • _))))) =
    t.factorial^2 • (z • (w • (s • _)))
  rw [smul_comm s n]
  rw [smul_comm w z, smul_comm w (d^2), smul_comm w n, smul_comm n z,
      smul_comm (t.factorial^2) z, ← mul_smul, ← mul_smul]
  have hd : n*d = t.factorial := Nat.factorial_mul_descFactorial hle
  rw [← hd]
  congr 2
  ring

/-- Two adjacent-layer traversals yield the product times `(t!)²`. -/
theorem middle_layer_integer_with_squares [Fintype ι] (t : ℕ)
    (hcard : Fintype.card ι = 2*t) (x : Finset ι → E) (T : Finset ι) (hT : T.card = t) :
    propagate Q hc (integerInjectionWithSquares Q hc t x) T =
      t.factorial^2 • (word Q hc univ • x Tᶜ) := by
  unfold integerInjectionWithSquares
  rw [middle_layer_integer_between Q hc Q hc t hcard x T hT, ← word_union Q hc disjoint_compl_right]
  simp

omit [DecidableEq ι] in
theorem inverse_word (P : ι → R) (hp : ∀ i j, Commute (P i) (P j))
    (hcross : ∀ i j, Commute (Q i) (P j)) (hinv : ∀ i, P i * Q i = 1) (S : Finset ι) :
    word P hp S * word Q hc S = 1 := by
  have hP : (S : Set ι).Pairwise (fun i j => Commute (P i) (P j)) := fun i _ j _ _ => hp i j
  have hQ : (S : Set ι).Pairwise (fun i j => Commute (Q i) (Q j)) := fun i _ j _ _ => hc i j
  have hx : (S : Set ι).Pairwise (fun i j => Commute (Q i) (P j)) := fun i _ j _ _ => hcross i j
  change S.noncommProd P hP * S.noncommProd Q hQ = _
  rw [← Finset.noncommProd_mul_distrib P Q hP hQ hx]
  have hall (i : ι) (_ : i ∈ S) : (P * Q) i = 1 := hinv i
  rw [Finset.noncommProd_eq_pow_card _ _ _ 1 hall, one_pow]

/-- Inverse queries on ascent cancel the omitted factors with a scalar-only injection. -/
theorem middle_layer_integer_inverse [Fintype ι] (P : ι → R) (hp : ∀ i j, Commute (P i) (P j))
    (hcross : ∀ i j, Commute (Q i) (P j)) (hinv : ∀ i, P i * Q i = 1) (t : ℕ)
    (hcard : Fintype.card ι = 2*t) (x : Finset ι → E) (T : Finset ι) (hT : T.card = t) :
    propagate P hp (integerInjection Q hc t x) T =
      t.factorial^2 • ((word P hp T * word Q hc Tᶜ) • x Tᶜ) := by
  have heq : integerInjectionBetween Q hc P hp t x = integerInjection Q hc t x := by
    funext U
    simp only [integerInjectionBetween, integerInjection, correctBetween,
      inverse_word Q hc P hp hcross hinv, one_smul]
  simpa only [heq] using middle_layer_integer_between Q hc P hp t hcard x T hT

/-- Integer traversal for commuting involutions, with no square correction at runtime. -/
theorem middle_layer_integer [Fintype ι] (hi : ∀ i, Q i * Q i = 1) (t : ℕ)
    (hcard : Fintype.card ι = 2*t) (x : Finset ι → E) (T : Finset ι) (hT : T.card = t) :
    propagate Q hc (integerInjection Q hc t x) T =
      t.factorial^2 • (word Q hc univ • x Tᶜ) := by
  have heq : integerInjectionWithSquares Q hc t x = integerInjection Q hc t x := by
    funext U
    simp only [integerInjectionWithSquares, integerInjectionBetween, integerInjection,
      correctBetween, word_involution Q hc hi, one_smul]
  simpa only [heq] using middle_layer_integer_with_squares Q hc t hcard x T hT

end AdaptiveDFT.MiddleLayer


