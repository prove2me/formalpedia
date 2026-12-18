-- Prove2me | solution 1 for Prove2MeLiang03102.bulk_formula_and_failure
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:38:51.449387+00:00
-- url     : https://prove2.me/submissions/7c455e44-1d3a-4078-824c-15092495a6fb

import Definitions.hex_90.hex_b8.Def_Prove2MeLiang03102

open Prove2MeLiang03102

-- The slice argument of Solved Conjectures, with the first heap kept separate.
-- Bit g records a losing position for gap g. The extra columns account for
-- positions where the first heap is no longer the smallest after a move.
private def mask (a m : ℕ) : ℕ :=
  let i := if m < 12 then m else 12 + m % 4
  let row := match a with
    | 0 => [330,328,265,297,297,297,297,297,297,297,297,297,297,297,297,297]
    | 1 => [657,165,0,594,594,660,660,528,594,594,594,594,594,594,594,594]
    | _ => [36,0,594,132,132,0,66,66,132,132,0,0,132,132,128,128]
  row[i]?.getD 0

private def loss (a b c : ℕ) : Bool :=
  let g := max b c - min b c
  (mask a (min b c)).testBit (if g < 5 then g else 5 + g % 5)

private def reply (h : ℕ) (f : ℕ → Bool) : Bool :=
  (decide (1 ≤ h) && f (h-1)) || (decide (h = 2) && f 0) || (decide (5 ≤ h) && f (h-4))

private def checkRow (a b c : ℕ) : Bool :=
  loss a b c == (decide (0 < a+b+c) && !(reply a (fun i => loss i b c) ||
    reply b (fun i => loss a i c) || reply c (fun i => loss a b i)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem small : (List.range 3).all (fun a => (List.range 20).all fun b =>
    (List.range 14).all fun g => checkRow a b (b+g)) = true := by decide +kernel

private lemma swap_loss (a b c : ℕ) : loss a b c = loss a c b := by
  unfold loss
  rw [min_comm b c, max_comm b c]

private lemma diagonal (a b c : ℕ) (hb : 12 ≤ b) (hc : 12 ≤ c) :
    loss a (b+4) (c+4) = loss a b c := by
  have eq : max (b+4) (c+4) - min (b+4) (c+4) = max b c - min b c := by omega
  have hm : mask a (min (b+4) (c+4)) = mask a (min b c) := by
    unfold mask
    rw [show (if min (b+4) (c+4) < 12 then min (b+4) (c+4) else 12 + min (b+4) (c+4) % 4) =
      (if min b c < 12 then min b c else 12 + min b c % 4) by split_ifs <;> omega]
  simp only [loss, eq, hm]

private lemma edge (a b c : ℕ) (h : b + 5 ≤ c) : loss a b (c+5) = loss a b c := by
  have eq : (if c+5-b < 5 then c+5-b else 5 + (c+5-b)%5) =
      (if c-b < 5 then c-b else 5 + (c-b)%5) := by split_ifs <;> omega
  simp only [loss, min_eq_left (show b ≤ c+5 by omega), min_eq_left (show b ≤ c by omega),
    max_eq_right (show b ≤ c+5 by omega), max_eq_right (show b ≤ c by omega), eq]

private lemma reply_big (h : ℕ) (f : ℕ → Bool) (hh : 5 ≤ h) :
    reply h f = (f (h-1) || f (h-4)) := by
  simp [reply, hh, show 1 ≤ h by omega, show h ≠ 2 by omega]

private lemma shift_both (a b c : ℕ) (hb : 16 ≤ b) (hc : 16 ≤ c) :
    checkRow a (b+4) (c+4) = checkRow a b c := by
  unfold checkRow
  rw [reply_big (b+4) _ (by omega), reply_big (c+4) _ (by omega),
    reply_big b _ (by omega), reply_big c _ (by omega)]
  simp only [show b+4-1 = b-1+4 by omega, show b+4-4 = b-4+4 by omega,
    show c+4-1 = c-1+4 by omega, show c+4-4 = c-4+4 by omega,
    diagonal _ b c (by omega) (by omega), diagonal _ (b-1) c (by omega) (by omega),
    diagonal _ (b-4) c (by omega) (by omega), diagonal _ b (c-1) (by omega) (by omega),
    diagonal _ b (c-4) (by omega) (by omega), show 0 < a+b+c by omega,
    show 0 < a+(b+4)+(c+4) by omega]

private lemma shift_last (a b c : ℕ) (h : b + 9 ≤ c) :
    checkRow a b (c+5) = checkRow a b c := by
  unfold checkRow
  rw [reply_big (c+5) _ (by omega), reply_big c _ (by omega)]
  simp only [reply, show c+5-1 = c-1+5 by omega, show c+5-4 = c-4+5 by omega,
    edge _ b c (by omega), edge _ (b-1) c (by omega), edge _ 0 c (by omega),
    edge _ (b-4) c (by omega), edge _ b (c-1) (by omega), edge _ b (c-4) (by omega),
    show 0 < a+b+c by omega, show 0 < a+b+(c+5) by omega]

private lemma checked (a b c : ℕ) (ha : a ≤ 2) : checkRow a b c = true := by
  have sorted (x y : ℕ) (h : x ≤ y) : checkRow a x y = true := by
    induction y using Nat.strong_induction_on generalizing x with
    | h y ih =>
      by_cases hx : 20 ≤ x
      · have e := shift_both a (x-4) (y-4) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 4 ≤ x), Nat.sub_add_cancel (by omega : 4 ≤ y)] at e
        exact e.trans (ih _ (by omega) _ (by omega))
      by_cases hy : x+14 ≤ y
      · have e := shift_last a x (y-5) (by omega)
        rw [Nat.sub_add_cancel (by omega : 5 ≤ y)] at e
        exact e.trans (ih _ (by omega) _ (by omega))
      have r := List.all_eq_true.mp small a (List.mem_range.mpr (by omega))
      have s := List.all_eq_true.mp r x (List.mem_range.mpr (by omega))
      simpa [Nat.add_sub_of_le h] using List.all_eq_true.mp s (y-x) (List.mem_range.mpr (by omega))
  rcases le_total b c with h | h
  · exact sorted b c h
  · have e := sorted c b h
    unfold checkRow at *
    simp only [swap_loss _ c b, swap_loss a c _, swap_loss a _ b, add_right_comm a c b] at e
    rw [Bool.or_assoc, Bool.or_comm (reply c _) (reply b _), ← Bool.or_assoc] at e
    exact e

private lemma step_cons (x : ℕ) (xs ys : List ℕ) :
    Step (x::xs) ys ↔ (∃ y, Allowed x y ∧ ys = y::xs) ∨
      ∃ zs, Step xs zs ∧ ys = x::zs := by
  constructor
  · rintro ⟨_ | ⟨z,l⟩, r, h, i, e, rfl, hi⟩
    · simp at e
      obtain ⟨rfl, rfl⟩ := e
      exact .inl ⟨i, hi, rfl⟩
    · simp at e
      obtain ⟨rfl, rfl⟩ := e
      exact .inr ⟨_, ⟨l, r, h, i, rfl, rfl, hi⟩, rfl⟩
  · rintro (⟨y, h, rfl⟩ | ⟨_, ⟨l, r, h, i, rfl, rfl, hi⟩, rfl⟩)
    · exact ⟨[], xs, x, y, rfl, rfl, h⟩
    · exact ⟨x::l, r, h, i, rfl, rfl, hi⟩

private lemma option_iff (a b c : ℕ) (P : List ℕ → Prop) :
    (∃ Q, Step [a,b,c] Q ∧ P Q) ↔ (∃ i, Allowed a i ∧ P [i,b,c]) ∨
      (∃ i, Allowed b i ∧ P [a,i,c]) ∨ (∃ i, Allowed c i ∧ P [a,b,i]) := by
  have nil (Q : List ℕ) : ¬ Step [] Q := by simp [Step]
  simp only [step_cons, nil, false_and, exists_const, or_false, or_and_right, exists_or]
  grind

private lemma reply_true (h : ℕ) (f : ℕ → Bool) :
    reply h f = true ↔ ∃ i, Allowed h i ∧ f i = true := by
  simp only [reply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((⟨e, u⟩ | ⟨e, u⟩) | ⟨e, u⟩)
    · exact ⟨_, by unfold Allowed; omega, u⟩
    · exact ⟨_, by unfold Allowed; omega, u⟩
    · exact ⟨_, by unfold Allowed; omega, u⟩
  · rintro ⟨i, e, u⟩
    unfold Allowed at e
    rcases (show (1 ≤ h ∧ h-1=i) ∨ (h=2 ∧ i=0) ∨ (5 ≤ h ∧ h-4=i) by omega) with h' | h' | h'
    · exact .inl (.inl ⟨h'.1, h'.2.symm ▸ u⟩)
    · exact .inl (.inr ⟨h'.1, h'.2 ▸ u⟩)
    · exact .inr ⟨h'.1, h'.2.symm ▸ u⟩

private lemma certificate (fuel a b c : ℕ) (ha : a ≤ 2) (hs : a+b+c ≤ fuel) :
    ¬ winsUpTo fuel [a,b,c] ↔ loss a b c = true := by
  induction fuel generalizing a b c with
  | zero =>
    obtain ⟨rfl,rfl,rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    simp [winsUpTo]; decide
  | succ n ih =>
    have pos : (∃ Q, Step [a,b,c] Q) ↔ 0 < a+b+c := by
      have e := option_iff a b c (fun _ => True)
      simp only [and_true] at e
      rw [e]
      have moves (k : ℕ) : (∃ i, Allowed k i) ↔ 0 < k := by
        constructor
        · rintro ⟨i,hi⟩; unfold Allowed at hi; omega
        · intro h; exact ⟨k-1, by unfold Allowed; omega⟩
      rw [moves,moves,moves]; omega
    have dec {k i : ℕ} (hi : Allowed k i) : i < k := by unfold Allowed at hi; omega
    have next : (∃ Q, Step [a,b,c] Q ∧ ¬ winsUpTo n Q) ↔
        (reply a (fun i => loss i b c) || reply b (fun i => loss a i c) ||
          reply c (fun i => loss a b i)) = true := by
      simp only [option_iff, Bool.or_eq_true, reply_true, or_assoc]
      refine or_congr (exists_congr fun i => and_congr_right fun hi => ?_)
        (or_congr (exists_congr fun i => and_congr_right fun hi => ?_)
          (exists_congr fun i => and_congr_right fun hi => ?_)) <;>
        have := dec hi <;> apply ih <;> omega
    have e := checked a b c ha
    rw [checkRow, beq_iff_eq] at e
    rw [winsUpTo, e, not_or, not_not, pos, next]
    simp

private lemma bulk (m g : ℕ) (hm : 12 ≤ m) :
    ¬ winning [2,m,m+g] ↔ (g=2 ∧ (m%4=0 ∨ m%4=1)) ∨ (3 ≤ g ∧ g%5=2) := by
  unfold winning
  rw [certificate _ _ _ _ (by decide) (by simp; omega)]
  simp only [loss, min_eq_left (Nat.le_add_right m g), max_eq_right (Nat.le_add_right m g),
    Nat.add_sub_cancel_left, mask, if_neg (not_lt.mpr hm)]
  have hm' : m % 4 < 4 := Nat.mod_lt _ (by decide)
  by_cases hg : g < 5
  · rw [if_pos hg]
    interval_cases g <;> interval_cases m % 4 <;> decide
  · rw [if_neg hg]
    have hg' : g % 5 < 5 := Nat.mod_lt _ (by decide)
    simp only [show g ≠ 2 by omega, show 3 ≤ g by omega, false_and, false_or, true_and]
    interval_cases g % 5 <;> interval_cases m % 4 <;> decide

theorem solution :
    (∀ m g : ℕ, 12 ≤ m →
      (¬ winning [2,m,m+g] ↔ (g=2 ∧ (m%4=0 ∨ m%4=1)) ∨ (3 ≤ g ∧ g%5=2))) ∧
    (∀ k : ℕ, 3 ≤ k → ¬ winning [2,4*k+1,4*k+3] ∧ winning [2,4*k+6,4*k+8]) := by
  refine ⟨bulk, fun k hk => ⟨(bulk (4*k+1) 2 (by omega)).mpr (by omega), ?_⟩⟩
  by_contra h
  have := (bulk (4*k+6) 2 (by omega)).mp h
  omega
