-- Prove2me | solution 1 for Miyadera2026.small_n
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:35:36.668226+00:00
-- url     : https://prove2.me/submissions/72bbff21-a4e2-471d-98cc-540435169bf4

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Interval

namespace Miyadera2026.SmallNPolynomial

open Finset

abbrev Word (n : ℕ) := Fin n → Bool

/-- The number of true entries, written as a sum to make concatenation additive. -/
def trueCount {n : ℕ} (w : Word n) : ℕ := ∑ j, if w j then 1 else 0

theorem trueCount_eq_card {n : ℕ} (w : Word n) :
    trueCount w = (univ.filter (fun j => w j = true)).card := by
  simp [trueCount]

private theorem trueCount_snoc {n : ℕ} (w : Word n) (b : Bool) :
    trueCount (Fin.snoc w b) = trueCount w + (if b then 1 else 0) := by
  unfold trueCount
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The entry at distance `d` from the last entry exists and is `b`. -/
def endAt {n : ℕ} (w : Word n) (d : ℕ) (b : Bool) : Prop :=
  ∃ j : Fin n, j.val + d + 1 = n ∧ w j = b

instance {n : ℕ} (w : Word n) (d : ℕ) (b : Bool) : Decidable (endAt w d b) := by
  unfold endAt
  infer_instance

abbrev lastIs {n : ℕ} (w : Word n) (b : Bool) : Prop := endAt w 0 b
abbrev lastPair {n : ℕ} (w : Word n) (b : Bool) : Prop := lastIs w b ∧ endAt w 1 b

/-- A nonempty word whose final run consists of one copy of `b`. -/
def endOne {n : ℕ} (w : Word n) (b : Bool) : Prop := lastIs w b ∧ ¬ lastPair w b

instance {n : ℕ} (w : Word n) (b : Bool) : Decidable (endOne w b) := by
  unfold endOne
  infer_instance

private theorem endAt_snoc_zero {n : ℕ} (w : Word n) (a b : Bool) :
    lastIs (Fin.snoc w a) b ↔ a = b := by
  constructor
  · rintro ⟨j, hj, h⟩
    have : j = Fin.last n := Fin.ext (by change j.val = n; omega)
    simpa [this] using h
  · intro h
    exact ⟨Fin.last n, by simp, by simpa using h⟩

private theorem endAt_snoc_succ {n : ℕ} (w : Word n) (a b : Bool) (d : ℕ) :
    endAt (Fin.snoc w a) (d + 1) b ↔ endAt w d b := by
  constructor
  · rintro ⟨j, hj, h⟩
    let k : Fin n := ⟨j.val, by omega⟩
    have hk : k.castSucc = j := rfl
    exact ⟨k, by dsimp [k]; omega, by simpa only [← hk, Fin.snoc_castSucc] using h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j.castSucc, by simp only [Fin.val_castSucc]; omega, by simpa using h⟩

private theorem admissible_iff {n : ℕ} (w : Word n) :
    IsAdmissible w ↔ ∀ (k : ℕ) (h : k + 2 < n) (b : Bool),
      ¬ (w ⟨k, by omega⟩ = b ∧ w ⟨k + 1, by omega⟩ = b ∧ w ⟨k + 2, h⟩ = b) := by
  constructor
  · intro hw k h b ⟨h₀, h₁, h₂⟩
    exact hw ⟨k, by omega⟩ h ⟨h₀.trans h₁.symm, h₁.trans h₂.symm⟩
  · intro hw j h ⟨h₀, h₁⟩
    exact hw j.val h _ ⟨h₀.trans h₁, h₁, rfl⟩

private theorem snoc_at {n k : ℕ} (w : Word n) (b : Bool) (h : k < n) :
    @Fin.snoc n (fun _ => Bool) w b ⟨k, by omega⟩ = w ⟨k, h⟩ := by
  change @Fin.snoc n (fun _ => Bool) w b (Fin.castSucc ⟨k, h⟩) = w ⟨k, h⟩
  simp only [Fin.snoc_castSucc]

private theorem admissible_snoc {n : ℕ} (w : Word n) (b : Bool) :
    IsAdmissible (Fin.snoc w b) ↔ IsAdmissible w ∧ ¬ lastPair w b := by
  simp only [admissible_iff]
  constructor
  · intro hw
    refine ⟨fun k hk c => ?_, ?_⟩
    · simpa only [snoc_at w b (show k < n by omega),
        snoc_at w b (show k + 1 < n by omega), snoc_at w b hk] using
        hw k (by omega) c
    · rintro ⟨⟨j, hj, hjb⟩, ⟨k, hk, hkb⟩⟩
      have h₁ : (⟨k.val + 1, by omega⟩ : Fin n) = j := Fin.ext (by change k.val + 1 = j.val; omega)
      have h₂ : (⟨k.val + 2, by omega⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by change k.val + 2 = n; omega)
      apply hw k.val (by omega) b
      rw [h₂, Fin.snoc_last, snoc_at w b k.isLt,
        snoc_at w b (show k.val + 1 < n by omega), h₁]
      exact ⟨hkb, hjb, rfl⟩
  · rintro ⟨hw, hend⟩ k hk c hbad
    rw [snoc_at w b (show k < n by omega), snoc_at w b (show k + 1 < n by omega)] at hbad
    by_cases hlt : k + 2 < n
    · rw [snoc_at w b hlt] at hbad
      exact hw k hlt c hbad
    · have h₂ : (⟨k + 2, hk⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by change k + 2 = n; omega)
      rw [h₂, Fin.snoc_last] at hbad
      obtain ⟨h₀, h₁, rfl⟩ := hbad
      exact hend ⟨⟨⟨k + 1, by omega⟩, by change k + 1 + 0 + 1 = n; omega, h₁⟩,
        ⟨⟨k, by omega⟩, by change k + 1 + 1 = n; omega, h₀⟩⟩

private theorem not_lastIs {n : ℕ} (w : Word n) (b : Bool) :
    ¬ lastIs w b ↔ n = 0 ∨ lastIs w (!b) := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    · let j : Fin n := ⟨n - 1, by omega⟩
      have hj : j.val + 0 + 1 = n := by dsimp [j]; omega
      have hne : w j ≠ b := fun hb => h ⟨j, hj, hb⟩
      exact Or.inr ⟨j, hj, by cases hval : w j <;> cases b <;> simp_all⟩
  · rintro (rfl | ⟨j, hj, hb⟩) ⟨k, hk, hkb⟩
    · exact Fin.elim0 k
    · have : j = k := Fin.ext (by omega)
      subst k
      cases b <;> simp_all

private theorem lastIs_split {n : ℕ} (w : Word n) (b : Bool) :
    lastIs w b ↔ endOne w b ∨ lastPair w b := by
  constructor
  · intro h
    by_cases hp : lastPair w b
    · exact Or.inr hp
    · exact Or.inl ⟨h, hp⟩
  · rintro (h | h) <;> exact h.1

private theorem sum_snoc {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Word (n + 1) → R) :
    (∑ w, f w) = ∑ b : Bool, ∑ w : Word n, f (Fin.snoc w b) := by
  calc
    (∑ w, f w) = ∑ p : Bool × Word n, f (Fin.snoc p.2 p.1) := by
      exact (Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (n + 1) => Bool) _ f fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type _

private theorem sum_bool {R : Type*} [AddCommMonoid R] (f : Bool → R) :
    (∑ b, f b) = f false + f true := by
  have h : (univ : Finset Bool) = {false, true} := by decide
  rw [h]
  simp

section Weights

variable {R : Type*} [CommSemiring R]

/-- The weight of admissible words satisfying `P`. -/
def weighted (X : R) {n : ℕ} (P : Word n → Prop) [DecidablePred P] : R :=
  ∑ w : Word n, if IsAdmissible w ∧ P w then X ^ trueCount w else 0

private theorem weighted_congr (X : R) {n : ℕ} (P Q : Word n → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ w, IsAdmissible w → (P w ↔ Q w)) :
    weighted X P = weighted X Q := by
  unfold weighted
  apply sum_congr rfl
  intro w _
  by_cases hw : IsAdmissible w <;> simp [hw, h w]

/-- The weight of words ending in `b`, including the empty word. -/
def sideA (X : R) (n : ℕ) (b : Bool) : R := weighted X (fun w : Word n => ¬ lastIs w (!b))

/-- The weight of words ending in a run of exactly one `b`. -/
def sideB (X : R) (n : ℕ) (b : Bool) : R := weighted X (fun w : Word n => endOne w b)

/-- The weight of words ending in two copies of `b`. -/
def sideC (X : R) (n : ℕ) (b : Bool) : R := weighted X (fun w : Word n => lastPair w b)

private theorem sideA_split (X : R) (n : ℕ) (b : Bool) :
    sideA X n b = (if n = 0 then 1 else 0) + sideB X n b + sideC X n b := by
  cases n with
  | zero =>
    have h : ∀ w : Word 0, IsAdmissible w := fun _ j => Fin.elim0 j
    have he (w : Word 0) (a : Bool) : ¬ lastIs w a := fun ⟨j, _, _⟩ => Fin.elim0 j
    simp [sideA, sideB, sideC, weighted, h, he, trueCount, endOne, show
      ∀ (w : Word 0) (a : Bool), ¬ lastPair w a from fun w a hp => he w a hp.1]
  | succ n =>
    simp only [sideA, sideB, sideC, weighted, Nat.succ_ne_zero, if_false, zero_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    by_cases hw : IsAdmissible w
    · simp only [not_lastIs, Nat.succ_ne_zero, false_or, Bool.not_not, hw, true_and]
      by_cases h : lastPair w b
      · simp [endOne, h]
      · simp [endOne, h]
    · simp [hw]

private theorem lastPair_snoc {n : ℕ} (w : Word n) (a b : Bool) :
    lastPair (Fin.snoc w a) b ↔ a = b ∧ lastIs w b := by
  change (lastIs (Fin.snoc w a) b ∧ endAt (Fin.snoc w a) (0 + 1) b) ↔ _
  rw [endAt_snoc_zero, endAt_snoc_succ]

private theorem endOne_snoc {n : ℕ} (w : Word n) (a b : Bool) :
    endOne (Fin.snoc w a) b ↔ a = b ∧ ¬ lastIs w b := by
  simp only [endOne, endAt_snoc_zero, lastPair_snoc]
  tauto

private theorem weighted_append (X : R) {n : ℕ} (b : Bool)
    (P : Word (n + 1) → Prop) (Q : Word n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ w a, (IsAdmissible (Fin.snoc w a) ∧ P (Fin.snoc w a)) ↔
      a = b ∧ IsAdmissible w ∧ Q w) :
    weighted X P = (if b then X else 1) * weighted X Q := by
  unfold weighted
  rw [sum_snoc, sum_bool, mul_sum]
  simp only [h, trueCount_snoc]
  cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, false_and,
    sum_const_zero, add_zero, zero_add, true_and, one_mul, pow_succ]
  all_goals
    apply sum_congr rfl
    intro w _
    by_cases hq : IsAdmissible w ∧ Q w <;> simp [hq, mul_comm]

private theorem sideB_step (X : R) (n : ℕ) (b : Bool) :
    sideB X (n + 1) b = (if b then X else 1) * sideA X n (!b) := by
  apply weighted_append
  intro w a
  simp only [endOne_snoc, admissible_snoc, Bool.not_not]
  exact ⟨fun h => ⟨h.2.1, h.1.1, h.2.2⟩,
    fun ⟨rfl, hw, hb⟩ => ⟨⟨hw, fun hp => hb hp.1⟩, rfl, hb⟩⟩

private theorem sideC_step (X : R) (n : ℕ) (b : Bool) :
    sideC X (n + 1) b = (if b then X else 1) * sideB X n b := by
  apply weighted_append
  intro w a
  simp only [lastPair_snoc, admissible_snoc, endOne]
  exact ⟨fun h => ⟨h.2.1, h.1.1, h.2.2, h.2.1 ▸ h.1.2⟩,
    fun ⟨rfl, hw, hb, hp⟩ => ⟨⟨hw, hp⟩, rfl, hb⟩⟩

/-- The four final-run states, ordered by final bit and run length. -/
structure RunWeights (R : Type*) where
  falseOne : R
  falseTwo : R
  trueOne : R
  trueTwo : R

/-- Append either bit. The empty word seeds the one-letter states. -/
def runWeights (X : R) : ℕ → RunWeights R
  | 0 => ⟨0, 0, 0, 0⟩
  | n + 1 =>
    let s := runWeights X n
    let empty : R := if n = 0 then 1 else 0
    ⟨empty + s.trueOne + s.trueTwo, s.falseOne,
      X * (empty + s.falseOne + s.falseTwo), X * s.trueOne⟩

theorem runWeights_spec (X : R) (n : ℕ) :
    runWeights X n = ⟨sideB X n false, sideC X n false, sideB X n true, sideC X n true⟩ := by
  induction n with
  | zero =>
    have he (w : Word 0) (b : Bool) : ¬ lastIs w b := fun ⟨j, _, _⟩ => Fin.elim0 j
    simp [runWeights, sideB, sideC, weighted, he, endOne]
  | succ n ih =>
    simp only [runWeights, ih, sideB_step, sideC_step, sideA_split, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true, one_mul]

/-- The weight of the empty word or words ending in false. -/
def A (X : R) (n : ℕ) : R :=
  (if n = 0 then 1 else 0) + (runWeights X n).falseOne + (runWeights X n).falseTwo

/-- The weight of words ending in exactly one true. -/
def B (X : R) (n : ℕ) : R := (runWeights X n).trueOne

theorem A_spec (X : R) (n : ℕ) : A X n = sideA X n false := by
  simp [A, runWeights_spec, sideA_split]

theorem B_spec (X : R) (n : ℕ) : B X n = sideB X n true := by
  simp [B, runWeights_spec]

end Weights

/-- Join the two halves and a marked bit. The right half is stored in reverse order. -/
private def join {L M : ℕ} (l : Word L) (b : Bool) (r : Word M) : Word (L + 1 + M) :=
  Fin.append (Fin.snoc l b) (fun j => r j.rev)

private theorem join_left {L M k : ℕ} (l : Word L) (b : Bool) (r : Word M) (hk : k < L) :
    join l b r ⟨k, by omega⟩ = l ⟨k, hk⟩ := by
  let j : Fin L := ⟨k, hk⟩
  change join l b r (j.castSucc.castAdd M) = l j
  simp [join]

private theorem join_middle {L M : ℕ} (l : Word L) (b : Bool) (r : Word M) :
    join l b r ⟨L, by omega⟩ = b := by
  change join l b r ((Fin.last L).castAdd M) = b
  simp [join]

private theorem join_right {L M k : ℕ} (l : Word L) (b : Bool) (r : Word M)
    (hk : L < k) (hk' : k < L + 1 + M) :
    join l b r ⟨k, hk'⟩ = r ⟨L + M - k, by omega⟩ := by
  let j : Fin M := ⟨k - (L + 1), by omega⟩
  have hj : j.natAdd (L + 1) = (⟨k, hk'⟩ : Fin (L + 1 + M)) := by
    apply Fin.ext
    change L + 1 + (k - (L + 1)) = k
    omega
  rw [← hj, join, Fin.append_right]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev, j]
  omega

private theorem endAt_value {n k d : ℕ} (w : Word n) (b : Bool) (hk : k + d + 1 = n) :
    endAt w d b ↔ w ⟨k, by omega⟩ = b := by
  constructor
  · rintro ⟨j, hj, hb⟩
    have he : j = (⟨k, by omega⟩ : Fin n) := Fin.ext (by change j.val = k; omega)
    simpa only [he] using hb
  · intro h
    exact ⟨⟨k, by omega⟩, hk, h⟩

private theorem join_left_endAt {L M k d : ℕ} (l : Word L) (b c : Bool) (r : Word M)
    (hk : k + d + 1 = L) :
    join l b r ⟨k, by omega⟩ = c ↔ endAt l d c := by
  rw [join_left l b r (show k < L by omega), endAt_value l c hk]

private theorem join_right_endAt {L M k d : ℕ} (l : Word L) (b c : Bool) (r : Word M)
    (hk : k = L + d + 1) (hk' : k < L + 1 + M) :
    join l b r ⟨k, hk'⟩ = c ↔ endAt r d c := by
  rw [join_right l b r (by omega) hk', endAt_value r c (show L + M - k + d + 1 = M by omega)]

/-- The only new forbidden triples are the ones containing the marked true entry. -/
private theorem admissible_join {L M : ℕ} (l : Word L) (r : Word M) :
    IsAdmissible (join l true r) ↔
      IsAdmissible l ∧ IsAdmissible r ∧ ¬ lastPair l true ∧ ¬ lastPair r true ∧
        ¬ (lastIs l true ∧ lastIs r true) := by
  simp only [admissible_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk b hbad
      exact h k (by omega) b (by
        simpa only [join_left l true r (show k < L by omega),
          join_left l true r (show k + 1 < L by omega), join_left l true r hk] using hbad)
    · intro k hk b ⟨h₀, h₁, h₂⟩
      let j := L + M - (k + 2)
      have hj : L < j := by dsimp [j]; omega
      have hu : j + 2 < L + 1 + M := by dsimp [j]; omega
      have eq₀ : L + M - j = k + 2 := by dsimp [j]; omega
      have eq₁ : L + M - (j + 1) = k + 1 := by dsimp [j]; omega
      have eq₂ : L + M - (j + 2) = k := by dsimp [j]; omega
      apply h j hu b
      rw [join_right l true r hj (by omega), join_right l true r (show L < j + 1 by omega) (by omega),
        join_right l true r (show L < j + 2 by omega) hu]
      exact ⟨(congrArg r (Fin.ext eq₀)).trans h₂, (congrArg r (Fin.ext eq₁)).trans h₁,
        (congrArg r (Fin.ext eq₂)).trans h₀⟩
    · rintro ⟨h₀, h₁⟩
      have ⟨j, hj, _⟩ := h₁
      apply h j.val (by omega) true
      have hm : j.val + 2 = L := by omega
      have hmid : (⟨j.val + 2, by omega⟩ : Fin (L + 1 + M)) = ⟨L, by omega⟩ := Fin.ext hm
      exact ⟨(join_left_endAt (k := j.val) (d := 1) l true true r hj).2 h₁,
        (join_left_endAt (k := j.val + 1) (d := 0) l true true r (by omega)).2 h₀,
        hmid ▸ join_middle l true r⟩
    · rintro ⟨h₀, h₁⟩
      have ⟨j, hj, _⟩ := h₁
      apply h L (by omega) true
      exact ⟨join_middle l true r,
        (join_right_endAt (k := L + 1) (d := 0) l true true r (by omega) (by omega)).2 h₀,
        (join_right_endAt (k := L + 2) (d := 1) l true true r (by omega) (by omega)).2 h₁⟩
    · rintro ⟨h₀, h₁⟩
      have ⟨j, hj, _⟩ := h₀
      have ⟨k, hk, _⟩ := h₁
      apply h j.val (by omega) true
      have hmid : (⟨j.val + 1, by omega⟩ : Fin (L + 1 + M)) = ⟨L, by omega⟩ :=
        Fin.ext (by change j.val + 1 = L; omega)
      exact ⟨(join_left_endAt (k := j.val) (d := 0) l true true r hj).2 h₀, hmid ▸ join_middle l true r,
        (join_right_endAt (k := j.val + 2) (d := 0) l true true r (by omega) (by omega)).2 h₁⟩
  · rintro ⟨hl, hr, hll, hrr, hlr⟩ k hk b ⟨h₀, h₁, h₂⟩
    by_cases hLeft : k + 2 < L
    · rw [join_left l true r (show k < L by omega)] at h₀
      rw [join_left l true r (show k + 1 < L by omega)] at h₁
      rw [join_left l true r hLeft] at h₂
      exact hl k hLeft b ⟨h₀, h₁, h₂⟩
    by_cases hRight : L < k
    · let j := L + M - (k + 2)
      have hj : j + 2 < M := by dsimp [j]; omega
      have eq₁ : L + M - (k + 1) = j + 1 := by dsimp [j]; omega
      have eq₂ : L + M - k = j + 2 := by dsimp [j]; omega
      apply hr j hj b
      rw [join_right l true r hRight (by omega)] at h₀
      rw [join_right l true r (show L < k + 1 by omega) (by omega)] at h₁
      rw [join_right l true r (show L < k + 2 by omega) hk] at h₂
      exact ⟨h₂, (congrArg r (Fin.ext eq₁.symm)).trans h₁,
        (congrArg r (Fin.ext eq₂.symm)).trans h₀⟩
    by_cases hm : k + 2 = L
    · have hmid : (⟨k + 2, hk⟩ : Fin (L + 1 + M)) = ⟨L, by omega⟩ := Fin.ext hm
      rw [hmid, join_middle] at h₂
      rw [← h₂] at h₀ h₁
      exact hll ⟨(join_left_endAt (k := k + 1) (d := 0) l true true r (by omega)).1 h₁,
        (join_left_endAt (k := k) (d := 1) l true true r (by omega)).1 h₀⟩
    by_cases hm : k + 1 = L
    · have hmid : (⟨k + 1, by omega⟩ : Fin (L + 1 + M)) = ⟨L, by omega⟩ := Fin.ext hm
      rw [hmid, join_middle] at h₁
      rw [← h₁] at h₀ h₂
      exact hlr ⟨(join_left_endAt (k := k) (d := 0) l true true r (by omega)).1 h₀,
        (join_right_endAt (k := k + 2) (d := 0) l true true r (by omega) hk).1 h₂⟩
    have hm : k = L := by omega
    subst k
    rw [join_middle] at h₀
    rw [← h₀] at h₁ h₂
    exact hrr ⟨(join_right_endAt (k := L + 1) (d := 0) l true true r (by omega) (by omega)).1 h₁,
      (join_right_endAt (k := L + 2) (d := 1) l true true r (by omega) hk).1 h₂⟩

private def joinEquiv (L M : ℕ) : Bool × (Word L × Word M) ≃ Word (L + 1 + M) where
  toFun p := join p.2.1 p.1 p.2.2
  invFun w := ⟨w ((Fin.last L).castAdd M),
    (fun j => w (j.castSucc.castAdd M)), fun j => w (j.rev.natAdd (L + 1))⟩
  left_inv := by
    rintro ⟨b, l, r⟩
    apply Prod.ext (join_middle l b r)
    apply Prod.ext <;> funext j <;> simp [join]
  right_inv w := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [join]
    · simp [join]

private theorem trueCount_join {L M : ℕ} (l : Word L) (b : Bool) (r : Word M) :
    trueCount (join l b r) = trueCount l + (if b then 1 else 0) + trueCount r := by
  unfold trueCount join
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  change trueCount (Fin.snoc l b) + (∑ j : Fin M, if r j.rev then 1 else 0) = _
  rw [trueCount_snoc]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

section Marked

variable {R : Type*} [CommSemiring R]

private def aTerm (X : R) {n : ℕ} (w : Word n) : R :=
  if IsAdmissible w ∧ ¬ lastIs w true then X ^ trueCount w else 0

private def bTerm (X : R) {n : ℕ} (w : Word n) : R :=
  if IsAdmissible w ∧ endOne w true then X ^ trueCount w else 0

private theorem sum_aTerm (X : R) (n : ℕ) : (∑ w : Word n, aTerm X w) = A X n :=
  (A_spec X n).symm

private theorem sum_bTerm (X : R) (n : ℕ) : (∑ w : Word n, bTerm X w) = B X n :=
  (B_spec X n).symm

private theorem ending_cases {n : ℕ} (w : Word n) :
    (¬ lastIs w true ∧ ¬ lastPair w true) ∨ endOne w true ∨
      (lastIs w true ∧ lastPair w true) := by
  by_cases h : lastIs w true
  · rcases (lastIs_split w true).mp h with he | hp
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨h, hp⟩)
  · exact Or.inl ⟨h, fun hp => h hp.1⟩

private theorem marked_term (X : R) {L M : ℕ} (l : Word L) (r : Word M) :
    (if IsAdmissible (join l true r) then X ^ trueCount (join l true r) else 0) =
      X * (aTerm X l * aTerm X r + bTerm X l * aTerm X r + aTerm X l * bTerm X r) := by
  rw [trueCount_join]
  simp only [admissible_join, aTerm, bTerm]
  by_cases hl : IsAdmissible l
  · by_cases hr : IsAdmissible r
    · rcases ending_cases l with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
        rcases ending_cases r with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ <;>
        simp [endOne, hl, hr, h₀, h₁, h₂, h₃, pow_add, mul_assoc, mul_comm, mul_left_comm]
    · simp [hr]
  · simp [hl]

private theorem sum_pair_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → R) (g : β → R) :
    (∑ p : α × β, f p.1 * g p.2) = (∑ a, f a) * (∑ b, g b) := by
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]

private theorem marked_at (X : R) (L M : ℕ) :
    weighted X (fun w : Word (L + 1 + M) => w ⟨L, by omega⟩ = true) =
      X * (A X L * A X M + B X L * A X M + A X L * B X M) := by
  let f (w : Word (L + 1 + M)) :=
    if IsAdmissible w ∧ w ⟨L, by omega⟩ = true then X ^ trueCount w else 0
  change (∑ w, f w) = _
  calc
    (∑ w, f w) = ∑ p : Bool × (Word L × Word M), f (join p.2.1 p.1 p.2.2) :=
      (Fintype.sum_equiv (joinEquiv L M) _ f (fun _ => rfl)).symm
    _ = ∑ p : Word L × Word M, f (join p.1 true p.2) := by
      rw [Fintype.sum_prod_type, sum_bool]
      simp only [f, join_middle, Bool.false_eq_true, and_false, if_false, sum_const_zero, zero_add]
    _ = _ := by
      simp only [f, join_middle, and_true, marked_term, ← mul_sum, sum_add_distrib,
        sum_pair_mul, sum_aTerm, sum_bTerm]

private theorem weighted_eq_sum (X : R) {n : ℕ} (P : Word n → Prop) [DecidablePred P] :
    weighted X P = ∑ w ∈ (adm n).filter P, X ^ trueCount w := by
  simp only [weighted, adm, filter_filter, sum_filter]

/-- The `A` recurrence counts admissible words that are empty or end in false. -/
theorem A_sum (X : R) (n : ℕ) :
    A X n = ∑ w ∈ (adm n).filter (fun w => n = 0 ∨ lastIs w false), X ^ trueCount w := by
  rw [A_spec, ← weighted_eq_sum]
  exact weighted_congr X _ _ (fun w _ => not_lastIs w true)

/-- The `B` recurrence counts admissible words whose final true run has length one. -/
theorem B_sum (X : R) (n : ℕ) :
    B X n = ∑ w ∈ (adm n).filter (fun w => endOne w true), X ^ trueCount w := by
  rw [B_spec, sideB, weighted_eq_sum]

theorem marked_weighted (X : R) {n : ℕ} (i : Fin n) :
    weighted X (fun w => w i = true) =
      X * (A X i.val * A X (n - 1 - i.val) + B X i.val * A X (n - 1 - i.val) +
        A X i.val * B X (n - 1 - i.val)) := by
  generalize hL : i.val = L
  generalize hM : n - 1 - L = M
  have hi := i.isLt
  have hn : n = L + 1 + M := by omega
  clear hM hi
  subst n
  have hIdx : i = (⟨L, by omega⟩ : Fin (L + 1 + M)) := Fin.ext hL
  rw [hIdx]
  exact marked_at X L M

/-- The marked-true generating sum, with both halves counted by the append recurrence. -/
theorem marked_true_sum (X : R) {n : ℕ} (i : Fin n) :
    (∑ w ∈ (adm n).filter (fun w => w i = true), X ^ trueCount w) =
      X * (A X i.val * A X (n - 1 - i.val) + B X i.val * A X (n - 1 - i.val) +
        A X i.val * B X (n - 1 - i.val)) := by
  rw [← weighted_eq_sum, marked_weighted]

end Marked

end Miyadera2026.SmallNPolynomial

namespace Miyadera2026
open Finset

private theorem encoded_count {α : Type*} (s : Finset α) (k : α → ℕ) (b : ℕ)
    (hb : 2 ≤ b) (hs : s.card < b - 1) :
    (∑ a ∈ s, b ^ k a) % (b - 1) = s.card := by
  have hbase : b ≡ 1 [MOD (b - 1)] := by
    have he : b = 1 + (b - 1) := by omega
    calc
      b % (b - 1) = (1 + (b - 1)) % (b - 1) := congrArg (· % (b - 1)) he
      _ = 1 % (b - 1) := Nat.add_mod_right _ _
  have h : (∑ a ∈ s, b ^ k a) ≡ ∑ _a ∈ s, 1 [MOD (b - 1)] := by
    apply Nat.ModEq.sum
    intro a _
    simpa only [one_pow] using hbase.pow (k a)
  change (∑ a ∈ s, b ^ k a) % (b - 1) = (∑ _a ∈ s, 1) % (b - 1) at h
  rw [← Finset.card_eq_sum_ones, Nat.mod_eq_of_lt hs] at h
  exact h

private theorem encoded_split {α : Type*} (s : Finset α) (k : α → ℕ) (b t : ℕ)
    (hb : 2 ≤ b) (hs : s.card < b - 1) :
    let P := ∑ a ∈ s, b ^ k a
    ((P / b ^ t) % (b - 1) = (s.filter fun a => t ≤ k a).card) ∧
    ((P % b ^ t) % (b - 1) = (s.filter fun a => k a < t).card) := by
  classical
  let hi := s.filter fun a => t ≤ k a
  let lo := s.filter fun a => k a < t
  let H := ∑ a ∈ hi, b ^ (k a - t)
  let L := ∑ a ∈ lo, b ^ k a
  have hsplit : (∑ a ∈ s, b ^ k a) = b ^ t * H + L := by
    simp only [H, L, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun a => t ≤ k a)]
    simp only [lo, hi, not_le]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [← pow_add, Nat.add_sub_of_le (mem_filter.mp ha).2]
  have htop : L < b ^ t := by
    cases t with
    | zero => simp [L, lo]
    | succ t =>
      have hcard : lo.card < b := (card_le_card (filter_subset _ _)).trans_lt (by omega : s.card < b)
      have hsum : L ≤ lo.card * b ^ t := calc
        L ≤ ∑ _a ∈ lo, b ^ t := by
          apply Finset.sum_le_sum
          intro a ha
          exact Nat.pow_le_pow_right (by omega) (by have := (mem_filter.mp ha).2; omega)
        _ = _ := by simp
      rw [pow_succ, Nat.mul_comm (b ^ t)]
      exact hsum.trans_lt (Nat.mul_lt_mul_of_pos_right hcard (pow_pos (by omega) _))
  have hdiv : 0 < b ^ t := pow_pos (by omega) _
  have hlo := encoded_count lo k b hb ((card_le_card (filter_subset _ _)).trans_lt hs)
  have hhi := encoded_count hi (fun a => k a - t) b hb ((card_le_card (filter_subset _ _)).trans_lt hs)
  dsimp only
  rw [hsplit, Nat.mul_add_div hdiv, Nat.div_eq_of_lt htop, add_zero,
    add_comm (b ^ t * H) L, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htop]
  exact ⟨hhi, hlo⟩

private def trueCount {n : ℕ} (e : Fin n → Bool) : ℕ := (univ.filter fun j => e j = true).card

private theorem surplus_count {n : ℕ} (e : Fin n → Bool) :
    surplus e = 2 * (trueCount e : ℤ) - n := by
  have sum_eq : (∑ j : Fin n, sgn (e j)) = ∑ j : Fin n, (2 * (if e j = true then 1 else 0) - 1 : ℤ) := by
    apply Finset.sum_congr rfl
    intro j _
    cases e j <;> norm_num [sgn]
  rw [surplus, sum_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_filter]
  simp [trueCount, Finset.sum_const]

private theorem complement_adm {n : ℕ} {e : Fin n → Bool} (he : e ∈ adm n) :
    (fun j => !e j) ∈ adm n := by
  simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  intro j hj h
  exact he j hj (by simpa using h)

private theorem complement_surplus {n : ℕ} (e : Fin n → Bool) :
    surplus (fun j => !e j) = -surplus e := by
  simp only [surplus, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases e j <;> norm_num [sgn]

private theorem D_count {n : ℕ} (i : Fin n) :
    D n i =
      (((adm n).filter fun e => e i = true ∧ n / 2 + 1 ≤ trueCount e).card : ℤ) -
      (((adm n).filter fun e => e i = true ∧ trueCount e < (n + 1) / 2).card : ℤ) := by
  classical
  have hsplit : D n i = (((keys n).filter fun e => e i = true).card : ℤ) -
      (((keys n).filter fun e => e i ≠ true).card : ℤ) := by
    rw [D, ← Finset.sum_filter_add_sum_filter_not (keys n) (fun e => e i = true)]
    have hp : (∑ e ∈ (keys n).filter (fun e => e i = true), sgn (e i)) =
        ∑ _e ∈ (keys n).filter (fun e => e i = true), 1 := by
      apply Finset.sum_congr rfl
      intro e he
      simp [sgn, (mem_filter.mp he).2]
    have hm : (∑ e ∈ (keys n).filter (fun e => e i ≠ true), sgn (e i)) =
        ∑ _e ∈ (keys n).filter (fun e => e i ≠ true), -1 := by
      apply Finset.sum_congr rfl
      intro e he
      simp [sgn, (mem_filter.mp he).2]
    rw [hp, hm]
    simp [sub_eq_add_neg]
  rw [hsplit]
  have hpos : (keys n).filter (fun e => e i = true) =
      (adm n).filter (fun e => e i = true ∧ n / 2 + 1 ≤ trueCount e) := by
    ext e
    simp only [keys, mem_filter, surplus_count]
    have h : 0 < 2 * (trueCount e : ℤ) - n ↔ n / 2 + 1 ≤ trueCount e := by omega
    rw [h]
    tauto
  rw [hpos]
  congr 1
  have hcard : ((keys n).filter fun e => e i ≠ true).card =
        ((adm n).filter fun e => e i = true ∧ trueCount e < (n + 1) / 2).card := by
      refine Finset.card_bij' (fun e _ j => !e j) (fun e _ j => !e j) ?_ ?_ ?_ ?_
      · intro e he
        have h := (mem_filter.mp (mem_filter.mp he).1)
        have hs := complement_surplus e
        rw [surplus_count] at hs
        refine mem_filter.mpr ⟨complement_adm h.1, ?_, ?_⟩
        · simpa using (mem_filter.mp he).2
        · have := h.2
          omega
      · intro e he
        have h := mem_filter.mp he
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨complement_adm h.1, ?_⟩, ?_⟩
        · change 0 < surplus (fun j => !e j)
          rw [complement_surplus, surplus_count]
          have := h.2.2
          omega
        · simp [h.2.1]
      · intro e he
        funext j
        simp
      · intro e he
        funext j
        simp
  exact_mod_cast hcard

end Miyadera2026

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace Miyadera2026

private def coefficientBase : Nat := 2 ^ 243

private structure Counts where
  falseOne : Nat
  falseTwo : Nat
  trueOne : Nat
  trueTwo : Nat

private def nextCounts (n : Nat) (s : Counts) : Counts :=
  let empty := if n = 0 then 1 else 0
  ⟨empty + s.trueOne + s.trueTwo, s.falseOne,
    coefficientBase * (empty + s.falseOne + s.falseTwo), coefficientBase * s.trueOne⟩

private def counts : Nat → Counts
  | 0 => ⟨0, 0, 0, 0⟩
  | n + 1 => nextCounts n (counts n)

private def sideWeights (n : Nat) : Nat × Nat :=
  let s := counts n
  ((if n = 0 then 1 else 0) + s.falseOne + s.falseTwo, s.trueOne)

private def centerWeight (ab cd : Nat × Nat) : Nat :=
  coefficientBase * (ab.1 * cd.1 + ab.2 * cd.1 + ab.1 * cd.2)

private theorem centerWeight_comm (ab cd : Nat × Nat) : centerWeight ab cd = centerWeight cd ab := by
  unfold centerWeight
  ring

private def encodedPositive (P n : Nat) : Nat :=
  (P / coefficientBase ^ (n / 2 + 1)) % (coefficientBase - 1)

private def encodedNegative (P n : Nat) : Nat :=
  (P % coefficientBase ^ ((n + 1) / 2)) % (coefficientBase - 1)

private def compareCounts (L M : Nat) : Bool :=
  let P := centerWeight (sideWeights L) (sideWeights M)
  let n := L + M + 1
  let pos := encodedPositive P n
  let neg := encodedNegative P n
  if L = 2 ∨ M = 2 then decide (pos < neg) else decide (neg < pos)

private def checkLengths (start length : Nat) : Bool :=
  (List.range' start length).all fun n => (List.range ((n + 1) / 2)).all fun L =>
    compareCounts L (n - 1 - L)

private theorem checkLengths_append (start len₁ len₂ : Nat)
    (h₁ : checkLengths start len₁ = true)
    (h₂ : checkLengths (start + len₁) len₂ = true) :
    checkLengths start (len₁ + len₂) = true := by
  unfold checkLengths at *
  rw [← List.range'_append_1, List.all_append, h₁, h₂]
  rfl

private theorem checkFrom7 : checkLengths 7 12 = true := by
  decide +kernel

private theorem checkFrom19 : checkLengths 19 12 = true := by
  decide +kernel

private theorem checkFrom31 : checkLengths 31 12 = true := by
  decide +kernel

private theorem checkFrom43 : checkLengths 43 12 = true := by
  decide +kernel

private theorem checkFrom55 : checkLengths 55 12 = true := by
  decide +kernel

private theorem checkFrom67 : checkLengths 67 12 = true := by
  decide +kernel

private theorem checkFrom79 : checkLengths 79 12 = true := by
  decide +kernel

private theorem checkFrom91 : checkLengths 91 12 = true := by
  decide +kernel

private theorem checkFrom103 : checkLengths 103 12 = true := by
  decide +kernel

private theorem checkFrom115 : checkLengths 115 12 = true := by
  decide +kernel

private theorem checkFrom127 : checkLengths 127 12 = true := by
  decide +kernel

private theorem checkFrom139 : checkLengths 139 12 = true := by
  decide +kernel

private theorem checkFrom151 : checkLengths 151 12 = true := by
  decide +kernel

private theorem checkFrom163 : checkLengths 163 12 = true := by
  decide +kernel

private theorem checkFrom175 : checkLengths 175 12 = true := by
  decide +kernel

private theorem checkFrom187 : checkLengths 187 12 = true := by
  decide +kernel

private theorem checkFrom199 : checkLengths 199 12 = true := by
  decide +kernel

private theorem checkFrom211 : checkLengths 211 12 = true := by
  decide +kernel

private theorem checkFrom223 : checkLengths 223 12 = true := by
  decide +kernel

private theorem checkFrom235 : checkLengths 235 8 = true := by
  decide +kernel

private theorem checkLengths_correct : checkLengths 7 236 = true := by
  exact checkLengths_append 7 12 224 checkFrom7
    (checkLengths_append 19 12 212 checkFrom19
    (checkLengths_append 31 12 200 checkFrom31
    (checkLengths_append 43 12 188 checkFrom43
    (checkLengths_append 55 12 176 checkFrom55
    (checkLengths_append 67 12 164 checkFrom67
    (checkLengths_append 79 12 152 checkFrom79
    (checkLengths_append 91 12 140 checkFrom91
    (checkLengths_append 103 12 128 checkFrom103
    (checkLengths_append 115 12 116 checkFrom115
    (checkLengths_append 127 12 104 checkFrom127
    (checkLengths_append 139 12 92 checkFrom139
    (checkLengths_append 151 12 80 checkFrom151
    (checkLengths_append 163 12 68 checkFrom163
    (checkLengths_append 175 12 56 checkFrom175
    (checkLengths_append 187 12 44 checkFrom187
    (checkLengths_append 199 12 32 checkFrom199
    (checkLengths_append 211 12 20 checkFrom211
    (checkLengths_append 223 12 8 checkFrom223
    (checkFrom235)))))))))))))))))))

private theorem compareCounts_true (L M : Nat) (hn : 7 ≤ L + M + 1) (hn' : L + M + 1 ≤ 242) :
    let P := centerWeight (sideWeights L) (sideWeights M)
    ((L = 2 ∨ M = 2) → encodedPositive P (L + M + 1) < encodedNegative P (L + M + 1)) ∧
    (¬ (L = 2 ∨ M = 2) → encodedNegative P (L + M + 1) < encodedPositive P (L + M + 1)) := by
  have hsorted (a b : Nat) (h : a ≤ b) (h₁ : 7 ≤ a + b + 1) (h₂ : a + b + 1 ≤ 242) :
      compareCounts a b = true := by
    have hnmem : a + b + 1 ∈ List.range' 7 236 := List.mem_range'_1.mpr (by omega)
    have hamem : a ∈ List.range ((a + b + 1 + 1) / 2) := List.mem_range.mpr (by omega)
    have hrow := List.all_eq_true.mp checkLengths_correct _ hnmem
    have hc := List.all_eq_true.mp hrow _ hamem
    simpa only [show a + b + 1 - 1 - a = b by omega] using hc
  have hcmp : compareCounts L M = true := by
    rcases le_total L M with h | h
    · exact hsorted L M h hn hn'
    · have hc := hsorted M L h (by omega) (by omega)
      rw [compareCounts] at hc ⊢
      rw [centerWeight_comm (sideWeights M) (sideWeights L), Nat.add_comm M L] at hc
      by_cases hp : L = 2 ∨ M = 2
      · simpa only [if_pos hp, if_pos hp.symm] using hc
      · have hm : ¬ (M = 2 ∨ L = 2) := fun ht => hp ht.symm
        simpa only [if_neg hp, if_neg hm] using hc
  rw [compareCounts] at hcmp
  constructor
  · intro h
    simpa only [if_pos h, decide_eq_true_eq] using hcmp
  · intro h
    simpa only [if_neg h, decide_eq_true_eq] using hcmp

end Miyadera2026

namespace Miyadera2026
open Finset

private theorem counts_spec (n : ℕ) : counts n =
    ⟨(SmallNPolynomial.runWeights coefficientBase n).falseOne,
      (SmallNPolynomial.runWeights coefficientBase n).falseTwo,
      (SmallNPolynomial.runWeights coefficientBase n).trueOne,
      (SmallNPolynomial.runWeights coefficientBase n).trueTwo⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [counts, ih]; rfl

private theorem sideWeights_spec (n : ℕ) : sideWeights n =
    (SmallNPolynomial.A coefficientBase n, SmallNPolynomial.B coefficientBase n) := by
  unfold sideWeights
  rw [counts_spec]
  rfl

private theorem D_encoded {n : ℕ} (hn : n ≤ 242) (i : Fin n) :
    let P := centerWeight (sideWeights i.val) (sideWeights (n - 1 - i.val))
    D n i = (encodedPositive P n : ℤ) - encodedNegative P n := by
  let s := (adm n).filter (fun e => e i = true)
  have hsum : (∑ e ∈ s, coefficientBase ^ trueCount e) =
      centerWeight (sideWeights i.val) (sideWeights (n - 1 - i.val)) := by
    rw [sideWeights_spec, sideWeights_spec]
    simpa only [s, centerWeight, trueCount, SmallNPolynomial.trueCount_eq_card] using
      SmallNPolynomial.marked_true_sum coefficientBase i
  have hcard : s.card ≤ 2 ^ n := calc
    s.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
    _ = _ := by simp
  have hbase : 2 ≤ coefficientBase := by decide
  have hsmall : s.card < coefficientBase - 1 := by
    have hpow : 2 ^ n ≤ 2 ^ 242 := Nat.pow_le_pow_right (by decide) hn
    exact (hcard.trans hpow).trans_lt (by decide)
  have hpos := (encoded_split s trueCount coefficientBase (n / 2 + 1) hbase hsmall).1
  have hneg := (encoded_split s trueCount coefficientBase ((n + 1) / 2) hbase hsmall).2
  rw [hsum] at hpos hneg
  dsimp only
  unfold encodedPositive encodedNegative
  rw [hpos, hneg, D_count]
  simp only [s, Finset.filter_filter]

theorem _root_.solution (n : ℕ) (hn : 7 ≤ n) (hn' : n ≤ 242) (i : Fin n) :
    ((i.val = 2 ∨ i.val + 3 = n) → D n i < 0) ∧
    (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < D n i) := by
  have hi := i.isLt
  have he : i.val + (n - 1 - i.val) + 1 = n := by omega
  have hindex : (i.val = 2 ∨ n - 1 - i.val = 2) ↔ (i.val = 2 ∨ i.val + 3 = n) := by omega
  have hs := compareCounts_true i.val (n - 1 - i.val) (by omega) (by omega)
  dsimp only at hs
  rw [he, hindex] at hs
  rw [D_encoded hn' i]
  exact ⟨fun h => by have := hs.1 h; omega, fun h => by have := hs.2 h; omega⟩

end Miyadera2026
