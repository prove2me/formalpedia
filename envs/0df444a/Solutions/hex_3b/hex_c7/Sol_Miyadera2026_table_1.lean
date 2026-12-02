-- Prove2me | solution 1 for Miyadera2026.table_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:59:16.084611+00:00
-- url     : https://prove2.me/submissions/f70cbeb9-4614-4a3a-b147-5207736a6c3f

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Miyadera's Table 1

The admissible-word enumeration from FastCoef and KeyDataShared is counted by a
four-state recurrence. Each digit in base `2^61` counts keys with a fixed number
of true answers. The finite checks use Lean's kernel.
-/

namespace Miyadera2026
open Finset Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def words : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (words n).map (Fin.cons false) ++ (words n).map (Fin.cons true)

private theorem mem_words (n : ℕ) (e : Fin n → Bool) : e ∈ words n := by
  induction n with
  | zero =>
    have he : e = Fin.elim0 := Subsingleton.elim _ _
    simp [words, he]
  | succ n ih =>
    have he := Fin.cons_self_tail e
    cases hb : e 0 with
    | false =>
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨Fin.tail e, ih _, by simpa only [hb] using he⟩
    | true =>
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨Fin.tail e, ih _, by simpa only [hb] using he⟩

private theorem words_nodup (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨ih.map ?_, ih.map ?_, ?_⟩
    · intro l r h
      exact funext fun j => congrFun h j.succ
    · intro l r h
      exact funext fun j => congrFun h j.succ
    · intro a ha b hb hab
      obtain ⟨l, _, hl⟩ := List.mem_map.mp ha
      obtain ⟨r, _, hr⟩ := List.mem_map.mp hb
      have he := congrFun (hl.trans (hab.trans hr.symm)) 0
      simp at he

private theorem sum_words {A : Type} [AddCommMonoid A] {n : ℕ}
    (p : (Fin n → Bool) → Prop) [DecidablePred p] (q : (Fin n → Bool) → Bool)
    (hq : ∀ e, q e = true ↔ p e) (f : (Fin n → Bool) → A) :
    ∑ e ∈ univ.filter p, f e = ((words n).map fun e => if q e then f e else 0).sum := by
  have hw : (words n).toFinset = univ := by
    ext e
    simp [mem_words]
  rw [Finset.sum_filter, ← List.sum_toFinset _ (words_nodup n), hw]
  apply Finset.sum_congr rfl
  intro e _
  simp only [hq]

private def noTriples : List Bool → Bool
  | a :: b :: c :: l => !(a == b && b == c) && noTriples (b :: c :: l)
  | _ => true

private theorem noTriples_cons_ne {a b : Bool} (h : a ≠ b) (l : List Bool) :
    noTriples (a :: b :: l) = noTriples (b :: l) := by
  cases l <;> cases a <;> cases b <;> simp_all [noTriples]

private theorem noTriples_spec (l : List Bool) : noTriples l = true ↔
    ∀ (k : ℕ) (h : k + 2 < l.length),
      ¬ (l[k]'(by omega) = l[k + 1]'(by omega) ∧ l[k + 1]'(by omega) = l[k + 2]) := by
  induction l with
  | nil => simp [noTriples]
  | cons a l ih =>
    cases l with
    | nil => simp [noTriples]
    | cons b l =>
      cases l with
      | nil => simp [noTriples]
      | cons c l =>
        have hb : (!(a == b && b == c)) = true ↔ ¬ (a = b ∧ b = c) := by
          cases a <;> cases b <;> cases c <;> decide
        rw [noTriples, Bool.and_eq_true, hb, ih]
        constructor
        · rintro ⟨h₀, hs⟩ (k | k) hk
          · exact h₀
          · exact hs k (by simpa using hk)
        · intro h
          exact ⟨h 0 (by simp), fun k hk => h (k + 1) (by simpa using hk)⟩

private theorem noTriples_word {n : ℕ} (e : Fin n → Bool) :
    noTriples (List.ofFn e) = true ↔ IsAdmissible e := by
  simp only [noTriples_spec, List.length_ofFn, List.getElem_ofFn, IsAdmissible]
  exact ⟨fun h j hj => h j.val hj, fun h k hk => h ⟨k, by omega⟩ hk⟩

private def base : ℕ := 2 ^ 61

private def pick (j : Option ℕ) (want : Bool) (l : List Bool) : Bool :=
  match j with
  | none => true
  | some k => l[k]?.all (· == want)

private def next (j : Option ℕ) : Option ℕ :=
  match j with
  | some (k + 1) => some k
  | _ => none

private def bitWeight (j : Option ℕ) (want b : Bool) : ℕ :=
  if j != some 0 || b == want then base ^ (if b then 1 else 0) else 0

private def wordWeight (j : Option ℕ) (want : Bool) (l : List Bool) : ℕ :=
  if pick j want l then base ^ l.count true else 0

private theorem wordWeight_cons (j : Option ℕ) (want b : Bool) (l : List Bool) :
    wordWeight j want (b :: l) = bitWeight j want b * wordWeight (next j) want l := by
  cases j with
  | none => cases b <;> simp [wordWeight, bitWeight, pick, next, pow_succ, mul_comm]
  | some j =>
    cases j with
    | zero =>
      cases b <;> cases want <;> simp [wordWeight, bitWeight, pick, next, pow_succ, mul_comm]
    | succ j =>
      cases b <;> simp [wordWeight, bitWeight, pick, next, pow_succ, mul_comm]
      · rfl
      · split <;> simp_all

private def wordSum (n : ℕ) (j : Option ℕ) (want : Bool) (test : List Bool → Bool) : ℕ :=
  ((words n).map fun e =>
    if test (List.ofFn e) then wordWeight j want (List.ofFn e) else 0).sum

private theorem wordSum_step (n : ℕ) (j : Option ℕ) (want : Bool) (test : List Bool → Bool) :
    wordSum (n + 1) j want test =
      bitWeight j want false * wordSum n (next j) want (fun l => test (false :: l)) +
      bitWeight j want true * wordSum n (next j) want (fun l => test (true :: l)) := by
  simp only [wordSum, words, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, wordWeight_cons,
    ← List.sum_map_mul_left, mul_ite, mul_zero]

private structure Counts where
  falseOne : ℕ
  falseTwo : ℕ
  trueOne : ℕ
  trueTwo : ℕ

-- Pattern matching forces a numeral before it is reused by the next kernel reduction.
private def withNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

private theorem withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : withNat n f = f n := by
  cases n <;> rfl

private def step (f t : ℕ) (s : Counts) : Counts :=
    withNat (f * s.falseOne) fun ff =>
    withNat (t * s.trueOne) fun tt =>
    withNat (f * s.falseTwo + tt) fun f₁ =>
    withNat (ff + t * s.trueTwo) fun t₁ =>
    ⟨f₁, tt, t₁, ff⟩

/-- Counts for the remaining suffix, given the last bit and its current run length. -/
private def counts : ℕ → Option ℕ → Bool → Counts
  | 0, _, _ => ⟨1, 1, 1, 1⟩
  | n + 1, j, want =>
    step (bitWeight j want false) (bitWeight j want true) (counts n (next j) want)

private theorem counts_spec (n : ℕ) (j : Option ℕ) (want : Bool) :
    counts n j want =
      ⟨wordSum n j want (fun l => noTriples (false :: l)),
       wordSum n j want (fun l => noTriples (false :: false :: l)),
       wordSum n j want (fun l => noTriples (true :: l)),
       wordSum n j want (fun l => noTriples (true :: true :: l))⟩ := by
  induction n generalizing j with
  | zero => cases j <;> simp [counts, wordSum, words, wordWeight, pick, noTriples]
  | succ n ih =>
    simp only [counts, step, withNat_eq, ih, wordSum_step]
    have hft (l : List Bool) : noTriples (false :: true :: l) = noTriples (true :: l) :=
      noTriples_cons_ne Bool.false_ne_true l
    have htf (l : List Bool) : noTriples (true :: false :: l) = noTriples (false :: l) :=
      noTriples_cons_ne (by decide) l
    simp [hft, htf, noTriples, wordSum]

private def packed : ℕ → ℕ → Bool → ℕ
  | 0, _, _ => 1
  | n + 1, i, want =>
    let j := some i
    let s := counts n (next j) want
    bitWeight j want false * s.falseOne + bitWeight j want true * s.trueOne

private theorem packed_wordSum (n i : ℕ) (want : Bool) :
    packed n i want = wordSum n (some i) want noTriples := by
  cases n with
  | zero => simp [packed, wordSum, words, wordWeight, pick, noTriples]
  | succ n => simp only [packed, counts_spec, wordSum_step]

private def dot (p s : Counts) : ℕ :=
  p.falseOne * s.falseOne + p.falseTwo * s.falseTwo + p.trueOne * s.trueOne + p.trueTwo * s.trueTwo

private def rowStep (f t : ℕ) (p : Counts) : Counts :=
  withNat (f * (p.trueOne + p.trueTwo)) fun f₁ =>
  withNat (f * p.falseOne) fun f₂ =>
  withNat (t * (p.falseOne + p.falseTwo)) fun t₁ =>
  withNat (t * p.trueOne) fun t₂ => ⟨f₁, f₂, t₁, t₂⟩

private theorem dot_step (p s : Counts) (f t : ℕ) :
    dot p (step f t s) = dot (rowStep f t p) s := by
  simp only [dot, step, rowStep, withNat_eq]
  ring

private def advance : ℕ → Counts → Counts
  | 0, p => p
  | k + 1, p => advance k (rowStep 1 base p)

private def suffixCounts : ℕ → Counts
  | 0 => ⟨1, 1, 1, 1⟩
  | n + 1 => step 1 base (suffixCounts n)

private theorem counts_none (n : ℕ) (want : Bool) : counts n none want = suffixCounts n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [counts, suffixCounts, next, ih]; rfl

private theorem dot_mark (k n : ℕ) (h : k < n) (want : Bool) (p : Counts) :
    dot p (counts n (some k) want) =
      dot (rowStep (bitWeight (some 0) want false) (bitWeight (some 0) want true) (advance k p))
        (suffixCounts (n - 1 - k)) := by
  induction k generalizing n p with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp only [counts, dot_step, advance, next, counts_none, Nat.add_sub_cancel,
        Nat.sub_zero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      change dot p (step 1 base (counts n (some k) want)) = _
      rw [dot_step, ih n (by omega), advance]
      congr 1
      exact congrArg suffixCounts (by omega)

private def prefixCounts : ℕ → Counts
  | 0 => ⟨1, 0, base, 0⟩
  | k + 1 => rowStep 1 base (prefixCounts k)

private theorem prefixCounts_eq (k : ℕ) : prefixCounts k = advance k ⟨1, 0, base, 0⟩ := by
  have h (n : ℕ) (p : Counts) : rowStep 1 base (advance n p) = advance n (rowStep 1 base p) := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => exact ih (rowStep 1 base p)
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixCounts, ih, h, advance]

private def buildStates : ℕ → Counts → Counts → List (Counts × Counts) → List (Counts × Counts)
  | 0, _, _, acc => acc.reverse
  | m + 1, ⟨p₁, p₂, p₃, p₄⟩, ⟨s₁, s₂, s₃, s₄⟩, acc =>
    let p : Counts := ⟨p₁, p₂, p₃, p₄⟩
    let s : Counts := ⟨s₁, s₂, s₃, s₄⟩
    buildStates m (rowStep 1 base p) (step 1 base s) ((p, s) :: acc)

private theorem buildStates_step (m : ℕ) (p s : Counts) (acc : List (Counts × Counts)) :
    buildStates (m + 1) p s acc = buildStates m (rowStep 1 base p) (step 1 base s) ((p, s) :: acc) := by
  cases p; cases s; rfl

private theorem buildStates_spec (m k : ℕ) (acc : List (Counts × Counts)) :
    buildStates m (prefixCounts k) (suffixCounts k) acc =
      acc.reverse ++ ((List.range' k m).map fun j => (prefixCounts j, suffixCounts j)) := by
  induction m generalizing k acc with
  | zero => simp [buildStates]
  | succ m ih =>
    rw [buildStates_step, ← prefixCounts.eq_2, ← suffixCounts.eq_2, ih, List.range'_succ]
    simp [List.append_assoc]

private def stateTable : List (Counts × Counts) := buildStates 60 (prefixCounts 0) (suffixCounts 0) []

private def stateAt (tab : List (Counts × Counts)) (k : ℕ) : Counts × Counts :=
  tab[k]?.getD (prefixCounts 0, suffixCounts 0)

private theorem stateAt_spec (k : ℕ) (hk : k < 60) :
    stateAt stateTable k = (prefixCounts k, suffixCounts k) := by
  simp [stateAt, stateTable, buildStates_spec, hk]

private def splitPacked (tab : List (Counts × Counts)) (n i : ℕ) (b : Bool) : ℕ :=
  let f := bitWeight (some 0) b false
  let t := bitWeight (some 0) b true
  match i with
  | 0 => dot ⟨f, 0, t, 0⟩ (stateAt tab (n - 1)).2
  | k + 1 => dot (rowStep f t (stateAt tab k).1) (stateAt tab (n - 1 - (k + 1))).2

private theorem splitPacked_eq (n i : ℕ) (hN : n ≤ 60) (hi : i < n) (b : Bool) :
    splitPacked stateTable n i b = packed n i b := by
  cases n with
  | zero => omega
  | succ n =>
    cases i with
    | zero => simp [splitPacked, packed, next, counts_none, dot, stateAt_spec _ (by omega : n < 60)]
    | succ i =>
      have hd : packed (n + 1) (i + 1) b = dot ⟨1, 0, base, 0⟩ (counts n (some i) b) := by
        simp [packed, next, bitWeight, dot]
      rw [hd, dot_mark i n (by omega), splitPacked, stateAt_spec i (by omega),
        stateAt_spec (n + 1 - 1 - (i + 1)) (by omega), prefixCounts_eq]
      congr 1
      exact congrArg suffixCounts (by omega)

private def numTrue {n : ℕ} (e : Fin n → Bool) : ℕ := (List.ofFn e).count true

private theorem packed_spec (n : ℕ) (i : Fin n) (b : Bool) :
    packed n i.val b = ∑ e ∈ (adm n).filter (fun e => e i = b), base ^ numTrue e := by
  rw [packed_wordSum, adm, filter_filter]
  rw [sum_words _ (fun e => noTriples (List.ofFn e) && pick (some i.val) b (List.ofFn e))]
  · simp only [wordSum, wordWeight, numTrue]
    congr 1
    apply List.map_congr_left
    intro e _
    cases noTriples (List.ofFn e) <;> cases pick (some i.val) b (List.ofFn e) <;> rfl
  · intro e
    simp [Bool.and_eq_true, noTriples_word, pick, i.isLt,
      show (⟨i.val, i.isLt⟩ : Fin n) = i from rfl]

private def digit (x k : ℕ) : ℕ := x / base ^ k % base

/-- A digit is the size of the corresponding fiber, since the entire set is smaller than the base. -/
private theorem digit_sum {α : Type} (s : Finset α) (f : α → ℕ) (k : ℕ)
    (hs : s.card < base) : digit (∑ x ∈ s, base ^ f x) k = (s.filter fun x => f x = k).card := by
  classical
  let hi := s.filter fun x => k ≤ f x
  let lo := s.filter fun x => f x < k
  let H := ∑ x ∈ hi, base ^ (f x - k)
  let L := ∑ x ∈ lo, base ^ f x
  have hb : 0 < base := by decide
  have hsplit : (∑ x ∈ s, base ^ f x) = base ^ k * H + L := by
    simp only [H, L, mul_sum]
    rw [← sum_filter_add_sum_filter_not s (fun x => k ≤ f x)]
    simp only [lo, hi, not_le]
    congr 1
    apply sum_congr rfl
    intro x hx
    rw [← pow_add, Nat.add_sub_of_le (mem_filter.mp hx).2]
  have hL : L < base ^ k := by
    cases k with
    | zero => simp [L, lo]
    | succ k =>
      have hlo : lo.card < base := (card_le_card (filter_subset _ _)).trans_lt hs
      calc
        L ≤ ∑ _x ∈ lo, base ^ k := by
          apply sum_le_sum
          intro x hx
          exact Nat.pow_le_pow_right hb (Nat.le_of_lt_succ (mem_filter.mp hx).2)
        _ = lo.card * base ^ k := by simp
        _ < base ^ (k + 1) := by
          rw [pow_succ, mul_comm (base ^ k)]
          exact Nat.mul_lt_mul_of_pos_right hlo (pow_pos hb _)
  have hf : hi.filter (fun x => f x = k) = s.filter (fun x => f x = k) := by
    ext x
    simp [hi, and_assoc, and_iff_right_of_imp fun h : f x = k => h.ge]
  have hmod : H ≡ ∑ x ∈ hi, if f x = k then 1 else 0 [MOD base] := by
    apply Nat.ModEq.sum
    intro x hx
    by_cases h : f x = k
    · simp [h, Nat.ModEq]
    · have hpos : 0 < f x - k := by have := (mem_filter.mp hx).2; omega
      have hdvd : base ∣ base ^ (f x - k) := dvd_pow_self _ (Nat.ne_of_gt hpos)
      simpa [Nat.ModEq, h] using Nat.mod_eq_zero_of_dvd hdvd
  rw [← sum_filter, ← card_eq_sum_ones, hf] at hmod
  unfold digit
  rw [hsplit, Nat.mul_add_div (pow_pos hb _), Nat.div_eq_of_lt hL, add_zero]
  exact Eq.trans hmod (Nat.mod_eq_of_lt ((card_le_card (filter_subset _ _)).trans_lt hs))

private theorem packed_digit (n : ℕ) (hn : n ≤ 60) (i : Fin n) (b : Bool) (k : ℕ) :
    digit (packed n i.val b) k =
      ((adm n).filter (fun e => e i = b ∧ numTrue e = k)).card := by
  rw [packed_spec, digit_sum, filter_filter]
  refine (card_le_univ _).trans_lt ?_
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, base]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans_lt (by decide)

private theorem numTrue_le {n : ℕ} (e : Fin n → Bool) : numTrue e ≤ n := by
  simpa [numTrue] using List.count_le_length (a := true) (l := List.ofFn e)

private theorem numTrue_cons {n : ℕ} (b : Bool) (e : Fin n → Bool) :
    numTrue (Fin.cons b e) = numTrue e + if b then 1 else 0 := by
  simp only [numTrue, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  cases b <;> simp

private theorem surplus_count {n : ℕ} (e : Fin n → Bool) :
    surplus e = 2 * (numTrue e : ℤ) - n := by
  induction n with
  | zero => simp [surplus, numTrue]
  | succ n ih =>
    rw [← Fin.cons_self_tail e, surplus, Fin.sum_univ_succ, numTrue_cons]
    change sgn (e 0) + surplus (Fin.tail e) = _
    rw [ih]
    cases e 0 <;> simp [sgn] <;> omega

private def weightAt (w : ℕ → ℕ) (n k : ℕ) : ℕ :=
  if n < 2 * k then w (2 * k - n) else 0

private theorem weightAt_numTrue (w : ℕ → ℕ) {n : ℕ} (e : Fin n → Bool) :
    weightAt w n (numTrue e) = if 0 < surplus e then w (surplus e).toNat else 0 := by
  rw [surplus_count, weightAt]
  have hpos : n < 2 * numTrue e ↔ 0 < 2 * (numTrue e : ℤ) - n := by omega
  have hval : 2 * numTrue e - n = (2 * (numTrue e : ℤ) - n).toNat := by omega
  simp only [hpos, hval]

private def sideFrom (w : ℕ → ℕ) (n p : ℕ) : ℕ :=
  ((List.range (n + 1)).map fun k => if n < 2 * k then w (2 * k - n) * digit p k else 0).sum

private def packedSide (w : ℕ → ℕ) (n i : ℕ) (b : Bool) : ℕ :=
  sideFrom w n (packed n i b)

private theorem packedSide_spec (w : ℕ → ℕ) (n : ℕ) (hn : n ≤ 60) (i : Fin n) (b : Bool) :
    packedSide w n i.val b = ∑ e ∈ (keys n).filter (fun e => e i = b), w (surplus e).toNat := by
  let s := (adm n).filter (fun e => e i = b)
  calc
    packedSide w n i.val b = ∑ k ∈ range (n + 1), weightAt w n k * digit (packed n i.val b) k := by
      rw [packedSide, sideFrom, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      apply sum_congr rfl
      intro k _
      by_cases hk : n < 2 * k <;> simp [weightAt, hk]
    _ = ∑ k ∈ range (n + 1), ∑ e ∈ s.filter (fun e => numTrue e = k), weightAt w n k := by
      apply sum_congr rfl
      intro k _
      rw [packed_digit n hn, sum_const, nsmul_eq_mul, mul_comm]
      simp only [s, filter_filter, Nat.cast_id]
    _ = ∑ e ∈ s, weightAt w n (numTrue e) :=
      sum_fiberwise_of_maps_to' (fun e _ => mem_range.mpr (Nat.lt_succ_of_le (numTrue_le e))) _
    _ = _ := by
      simp only [weightAt_numTrue, ← sum_filter, s, keys, filter_filter, and_comm]

private def packedMargin (w : ℕ → ℕ) (n i : ℕ) : ℤ :=
  (packedSide w n i true : ℤ) - packedSide w n i false

private theorem packedMargin_spec (w : ℕ → ℕ) (n : ℕ) (hn : n ≤ 60) (i : Fin n) :
    (packedMargin w n i.val : ℝ) = Dw (fun d => (w d : ℝ)) n i := by
  have hneg : (keys n).filter (fun e => ¬ e i = true) = (keys n).filter (fun e => e i = false) := by
    ext e
    cases e i <;> simp
  simp only [packedMargin, Int.cast_sub, packedSide_spec w n hn i, Nat.cast_sum, Int.cast_sum,
    Int.cast_natCast]
  rw [Dw, ← sum_filter_add_sum_filter_not (keys n) (fun e => e i = true), hneg]
  have htrue : (∑ e ∈ (keys n).filter (fun e => e i = true), (w (surplus e).toNat : ℝ) * (sgn (e i) : ℝ)) =
      ∑ e ∈ (keys n).filter (fun e => e i = true), (w (surplus e).toNat : ℝ) := by
    apply sum_congr rfl
    intro e he
    simp [sgn, (mem_filter.mp he).2]
  have hfalse : (∑ e ∈ (keys n).filter (fun e => e i = false), (w (surplus e).toNat : ℝ) * (sgn (e i) : ℝ)) =
      -(∑ e ∈ (keys n).filter (fun e => e i = false), (w (surplus e).toNat : ℝ)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro e he
    simp [sgn, (mem_filter.mp he).2]
  rw [htrue, hfalse, sub_eq_add_neg]

private def squared (d : ℕ) : ℕ := d ^ 2
private def exponential (d : ℕ) : ℕ := 2 ^ d
private def atLeastThree (d : ℕ) : ℕ := if 3 ≤ d then 1 else 0
private def exactlyOne (d : ℕ) : ℕ := if d = 1 then 1 else 0

private theorem cast_squared (d : ℕ) : (squared d : ℝ) = (d : ℝ) ^ 2 := by simp [squared]
private theorem cast_exponential (d : ℕ) : (exponential d : ℝ) = (2 : ℝ) ^ d := by simp [exponential]
private theorem cast_atLeastThree (d : ℕ) : (atLeastThree d : ℝ) = if 3 ≤ d then 1 else 0 := by
  split <;> simp_all [atLeastThree]
private theorem cast_exactlyOne (d : ℕ) : (exactlyOne d : ℝ) = if d = 1 then 1 else 0 := by
  split <;> simp_all [exactlyOne]

private def eleven : Fin 11 → Bool := ![true, true, false, true, true, false, true, true,
  false, true, true]

private def regularBit (n i : ℕ) : Bool := !(i == 2 || i + 3 == n)
private def elevenBit (i : ℕ) : Bool := !(i == 2 || i == 5 || i == 8)

private theorem elevenBit_eq : ∀ i : Fin 11, elevenBit i.val = eleven i := by
  decide +kernel

private def strictSign (b : Bool) (v : ℤ) : Bool :=
  if b then decide (0 < v) else decide (v < 0)

private structure WeightTotals where
  square : ℕ
  power : ℕ
  threshold : ℕ
  one : ℕ

private def addWeights (count d : ℕ) (a : WeightTotals) : WeightTotals :=
  withNat (squared d * count + a.square) fun s =>
  withNat (exponential d * count + a.power) fun p =>
  withNat (atLeastThree d * count + a.threshold) fun t =>
  withNat (exactlyOne d * count + a.one) fun o => ⟨s, p, t, o⟩

private def computeTotals (n p : ℕ) : List ℕ → WeightTotals
  | [] => ⟨0, 0, 0, 0⟩
  | k :: ks =>
    let a := computeTotals n p ks
    if n < 2 * k then
      withNat (digit p k) fun c => if c = 0 then a else addWeights c (2 * k - n) a
    else a

private theorem computeTotals_spec (n p : ℕ) (ks : List ℕ) :
    let total (w : ℕ → ℕ) := (ks.map fun k => if n < 2 * k then w (2 * k - n) * digit p k else 0).sum
    computeTotals n p ks = ⟨total squared, total exponential, total atLeastThree, total exactlyOne⟩ := by
  dsimp only
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases hk : n < 2 * k
    · by_cases hz : digit p k = 0
      · simp [computeTotals, withNat_eq, hk, hz, ih]
      · simp [computeTotals, withNat_eq, hk, hz, ih, addWeights]
    · simp [computeTotals, hk, ih]

private def checkWeights (n i : ℕ) (p q : WeightTotals) : Bool :=
  let target := if n = 11 then elevenBit i else regularBit n i
  strictSign target ((p.square : ℤ) - q.square) &&
  strictSign target ((p.power : ℤ) - q.power) &&
  (if n = 10 ∧ (i = 4 ∨ i = 5) then (p.threshold : ℤ) - q.threshold == 0
   else strictSign (regularBit n i) ((p.threshold : ℤ) - q.threshold)) &&
  (if 9 ≤ n ∧ n % 2 = 1 then strictSign (regularBit n i) ((p.one : ℤ) - q.one) else true)

private def checkCell (tab : List (Counts × Counts)) (n i : ℕ) : Bool :=
  withNat (splitPacked tab n i true) fun p =>
  withNat (splitPacked tab n i false) fun q =>
  checkWeights n i (computeTotals n p (List.range (n + 1))) (computeTotals n q (List.range (n + 1)))


private def withTable {α : Type} (tab : List (Counts × Counts)) (f : List (Counts × Counts) → α) : α :=
  match tab with
  | [] => f []
  | a :: l => f (a :: l)

private theorem withTable_eq {α : Type} (tab : List (Counts × Counts)) (f : List (Counts × Counts) → α) :
    withTable tab f = f tab := by
  cases tab <;> rfl

private def checkLengths (start length : ℕ) : Bool :=
  withTable stateTable fun tab =>
    (List.range' start length).all fun n => (List.range n).all (checkCell tab n)

private theorem checkLengths_append (start a b : ℕ)
    (ha : checkLengths start a = true) (hb : checkLengths (start + a) b = true) :
    checkLengths start (a + b) = true := by
  simp only [checkLengths, withTable_eq] at *
  rw [← List.range'_append_1, List.all_append, ha, hb]
  rfl

private theorem check7 : checkLengths 7 9 = true := by decide +kernel
private theorem check16 : checkLengths 16 9 = true := by decide +kernel
private theorem check25 : checkLengths 25 9 = true := by decide +kernel
private theorem check34 : checkLengths 34 9 = true := by decide +kernel
private theorem check43 : checkLengths 43 9 = true := by decide +kernel
private theorem check52 : checkLengths 52 9 = true := by decide +kernel

private theorem checkTable : checkLengths 7 54 = true :=
  checkLengths_append 7 9 45 check7
    (checkLengths_append 16 9 36 check16
      (checkLengths_append 25 9 27 check25
        (checkLengths_append 34 9 18 check34
          (checkLengths_append 43 9 9 check43 check52))))

private theorem checkCell_true {n : ℕ} (hn : 7 ≤ n) (hN : n ≤ 60) (i : Fin n) :
    checkCell stateTable n i.val = true := by
  have hmem : n ∈ List.range' 7 54 := List.mem_range'_1.mpr (by omega)
  have ht := checkTable
  simp only [checkLengths, withTable_eq] at ht
  exact List.all_eq_true.mp (List.all_eq_true.mp ht n hmem) i.val (List.mem_range.mpr i.isLt)

private theorem cell_signs {n : ℕ} (hn : 7 ≤ n) (hN : n ≤ 60) (i : Fin n) :
    let target := if n = 11 then elevenBit i.val else pattern n i
    strictSign target (packedMargin squared n i.val) = true ∧
    strictSign target (packedMargin exponential n i.val) = true ∧
    (if n = 10 ∧ (i.val = 4 ∨ i.val = 5) then packedMargin atLeastThree n i.val == 0
     else strictSign (pattern n i) (packedMargin atLeastThree n i.val)) = true ∧
    (if 9 ≤ n ∧ n % 2 = 1 then strictSign (pattern n i) (packedMargin exactlyOne n i.val)
      else true) = true := by
  simpa only [checkCell, checkWeights, withNat_eq, splitPacked_eq n i.val hN i.isLt, packedMargin,
    packedSide, computeTotals_spec, WeightTotals.square, WeightTotals.power, WeightTotals.threshold,
    WeightTotals.one, sideFrom, Bool.and_eq_true, and_assoc, pattern, regularBit] using checkCell_true hn hN i

private theorem sign_of_packed {w : ℕ → ℕ} {u : ℕ → ℝ} (hw : ∀ d, (w d : ℝ) = u d)
    {n : ℕ} (hN : n ≤ 60) (i : Fin n) (b : Bool)
    (h : strictSign b (packedMargin w n i.val) = true) :
    (b = true → 0 < Dw u n i) ∧ (b = false → Dw u n i < 0) := by
  have heq := packedMargin_spec w n hN i
  simp_rw [hw] at heq
  rw [← heq]
  cases b <;> simp [strictSign] at h ⊢ <;> exact_mod_cast h

private theorem threshold_tie (i : Fin 10) (hi : i.val = 4 ∨ i.val = 5) :
    Dw (fun d => if 3 ≤ d then 1 else 0) 10 i = 0 := by
  have hz : packedMargin atLeastThree 10 i.val = 0 := by
    simpa only [true_and, if_pos, hi, beq_iff_eq] using
      (cell_signs (n := 10) (by decide) (by decide) i).2.2.1
  have heq := packedMargin_spec atLeastThree 10 (by decide) i
  simpa only [cast_atLeastThree, hz, Int.cast_zero] using heq.symm

private noncomputable def scoreAt (w : ℕ → ℝ) (n : ℕ) (i : Fin n) (b : Bool) : ℝ :=
  ∑ e ∈ keys n, if b = e i then w (surplus e).toNat else 0

private theorem score_eq_sum_scoreAt (w : ℕ → ℝ) (n : ℕ) (s : Fin n → Bool) :
    score w n s = ∑ i, scoreAt w n i (s i) := by
  classical
  unfold score scoreAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private theorem scoreAt_difference (w : ℕ → ℝ) (n : ℕ) (i : Fin n) :
    scoreAt w n i true - scoreAt w n i false = Dw w n i := by
  rw [scoreAt, scoreAt, ← Finset.sum_sub_distrib, Dw]
  apply Finset.sum_congr rfl
  intro e _
  cases e i <;> simp [sgn]

private theorem best_by_sign (w : ℕ → ℝ) (n : ℕ) (s : Fin n → Bool)
    (hs : ∀ i, (s i = true → 0 < Dw w n i) ∧ (s i = false → Dw w n i < 0)) :
    IsUniqueOptimal w n s := by
  intro t ht
  rw [score_eq_sum_scoreAt, score_eq_sum_scoreAt]
  have step (i : Fin n) (hi : t i ≠ s i) : scoreAt w n i (t i) < scoreAt w n i (s i) := by
    have heq := scoreAt_difference w n i
    cases hti : t i <;> cases hsi : s i
    · exact (hi (hti.trans hsi.symm)).elim
    · linarith [(hs i).1 hsi]
    · linarith [(hs i).2 hsi]
    · exact (hi (hti.trans hsi.symm)).elim
  have ex : ∃ i, t i ≠ s i := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨i, hi⟩ := ex
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, step i hi⟩
  by_cases hj : t j = s j
  · rw [hj]
  · exact (step j hj).le

theorem table_1 :
    (∀ n, 7 ≤ n → n ≤ 60 → n ≠ 11 →
      IsUniqueOptimal (fun d => (d : ℝ) ^ 2) n (pattern n) ∧
      IsUniqueOptimal (fun d => (2 : ℝ) ^ d) n (pattern n)) ∧
    IsUniqueOptimal (fun d => (d : ℝ) ^ 2) 11 ![true, true, false, true, true, false, true, true,
      false, true, true] ∧
    IsUniqueOptimal (fun d => (2 : ℝ) ^ d) 11 ![true, true, false, true, true, false, true, true,
      false, true, true] ∧
    (∀ n, 7 ≤ n → n ≤ 60 → n ≠ 10 →
      IsUniqueOptimal (fun d => if 3 ≤ d then 1 else 0) n (pattern n)) ∧
    (Dw (fun d => if 3 ≤ d then 1 else 0) 10 4 = 0 ∧ Dw (fun d => if 3 ≤ d then 1 else 0) 10 5 = 0 ∧
      ∀ i : Fin 10, i ≠ 4 → i ≠ 5 →
        (pattern 10 i = true → 0 < Dw (fun d => if 3 ≤ d then 1 else 0) 10 i) ∧
        (pattern 10 i = false → Dw (fun d => if 3 ≤ d then 1 else 0) 10 i < 0)) ∧
    (∀ n, 9 ≤ n → n ≤ 59 → n % 2 = 1 →
      IsUniqueOptimal (fun d => if d = 1 then 1 else 0) n (pattern n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn hN h11
    constructor <;> apply best_by_sign <;> intro i
    · exact sign_of_packed cast_squared hN i _ (by simpa only [if_neg h11] using (cell_signs hn hN i).1)
    · exact sign_of_packed cast_exponential hN i _ (by simpa only [if_neg h11] using (cell_signs hn hN i).2.1)
  · change IsUniqueOptimal _ 11 eleven
    apply best_by_sign
    intro i
    exact sign_of_packed cast_squared (by decide) i _ (by
      simpa [elevenBit_eq] using (cell_signs (n := 11) (by decide) (by decide) i).1)
  · change IsUniqueOptimal _ 11 eleven
    apply best_by_sign
    intro i
    exact sign_of_packed cast_exponential (by decide) i _ (by
      simpa [elevenBit_eq] using (cell_signs (n := 11) (by decide) (by decide) i).2.1)
  · intro n hn hN h10
    apply best_by_sign
    intro i
    have ht : ¬ (n = 10 ∧ (i.val = 4 ∨ i.val = 5)) := fun h => h10 h.1
    exact sign_of_packed cast_atLeastThree hN i _ (by
      simpa only [if_neg ht] using (cell_signs hn hN i).2.2.1)
  · refine ⟨threshold_tie 4 (by decide), threshold_tie 5 (by decide), ?_⟩
    intro i h4 h5
    have ht : ¬ (i.val = 4 ∨ i.val = 5) := by
      rintro (h | h)
      · exact h4 (Fin.ext h)
      · exact h5 (Fin.ext h)
    exact sign_of_packed cast_atLeastThree (by decide) i _ (by
      simpa [ht] using (cell_signs (n := 10) (by decide) (by decide) i).2.2.1)
  · intro n hn hN hodd
    apply best_by_sign
    intro i
    have h7 : 7 ≤ n := by omega
    have h60 : n ≤ 60 := by omega
    exact sign_of_packed cast_exactlyOne h60 i _ (by
      simpa only [if_pos (And.intro hn hodd)] using (cell_signs h7 h60 i).2.2.2)

end Miyadera2026

open Miyadera2026

theorem solution :
    (∀ n, 7 ≤ n → n ≤ 60 → n ≠ 11 →
      IsUniqueOptimal (fun d => (d : ℝ) ^ 2) n (pattern n) ∧
      IsUniqueOptimal (fun d => (2 : ℝ) ^ d) n (pattern n)) ∧
    IsUniqueOptimal (fun d => (d : ℝ) ^ 2) 11 ![true, true, false, true, true, false, true, true,
      false, true, true] ∧
    IsUniqueOptimal (fun d => (2 : ℝ) ^ d) 11 ![true, true, false, true, true, false, true, true,
      false, true, true] ∧
    (∀ n, 7 ≤ n → n ≤ 60 → n ≠ 10 →
      IsUniqueOptimal (fun d => if 3 ≤ d then 1 else 0) n (pattern n)) ∧
    (Dw (fun d => if 3 ≤ d then 1 else 0) 10 4 = 0 ∧ Dw (fun d => if 3 ≤ d then 1 else 0) 10 5 = 0 ∧
      ∀ i : Fin 10, i ≠ 4 → i ≠ 5 →
        (pattern 10 i = true → 0 < Dw (fun d => if 3 ≤ d then 1 else 0) 10 i) ∧
        (pattern 10 i = false → Dw (fun d => if 3 ≤ d then 1 else 0) 10 i < 0)) ∧
    (∀ n, 9 ≤ n → n ≤ 59 → n % 2 = 1 →
      IsUniqueOptimal (fun d => if d = 1 then 1 else 0) n (pattern n)) := Miyadera2026.table_1
