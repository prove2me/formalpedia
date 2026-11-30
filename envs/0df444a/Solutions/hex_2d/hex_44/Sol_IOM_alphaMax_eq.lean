-- Prove2me | solution 1 for IOM.alphaMax_eq
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T15:24:19.576434+00:00
-- url     : https://prove2.me/submissions/6784399e-f5c8-43a1-beef-1dd61e8cf467

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace IOM.Alpha

def dd (v r c y : ℕ) : ℕ := ((y + r + c) % 2 ^ v) ^^^ y

theorem dd_succ (v r c y : ℕ) :
    dd (v + 1) r c y = 2 * dd v (r / 2) ((y % 2 + r % 2 + c) / 2) (y / 2) + (r % 2 + c) % 2 := by
  unfold dd
  have h1 : (y + r + c) / 2 = y / 2 + r / 2 + (y % 2 + r % 2 + c) / 2 := by omega
  have h2 : (y + r + c) % 2 ^ (v + 1) / 2 = (y / 2 + r / 2 + (y % 2 + r % 2 + c) / 2) % 2 ^ v := by
    rw [pow_succ', Nat.mod_mul_right_div_self, h1]
  have h3 : (y + r + c) % 2 ^ (v + 1) % 2 = (y + r + c) % 2 := by
    rw [pow_succ']; exact Nat.mod_mul_right_mod _ _ _
  set A := (y + r + c) % 2 ^ (v + 1) with hA
  have e : A ^^^ y = 2 * ((A ^^^ y) / 2) + (A ^^^ y) % 2 := by omega
  have h4 : (A ^^^ y) % 2 = (r % 2 + c) % 2 := by rw [Nat.xor_mod_two_eq]; omega
  rw [e, Nat.xor_div_two, h4, h2]
  


def T (v r c : ℕ) : Finset ℕ := (Finset.range (2 ^ v)).image (dd v r c)

theorem T_succ (v r c : ℕ) :
    T (v + 1) r c = (T v (r / 2) ((0 + r % 2 + c) / 2) ∪ T v (r / 2) ((1 + r % 2 + c) / 2)).image
      (fun e => 2 * e + (r % 2 + c) % 2) := by
  ext x
  simp only [T, Finset.mem_image, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨dd v (r / 2) ((y % 2 + r % 2 + c) / 2) (y / 2), ?_, (dd_succ v r c y).symm⟩
    have hy2 : y / 2 < 2 ^ v := by rw [pow_succ] at hy; omega
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · left; exact ⟨y / 2, hy2, by rw [h]⟩
    · right; exact ⟨y / 2, hy2, by rw [h]⟩
  · rintro ⟨e, (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩), rfl⟩
    · refine ⟨2 * y + 0, by rw [pow_succ]; omega, ?_⟩
      rw [dd_succ]; congr 3 <;> omega
    · refine ⟨2 * y + 1, by rw [pow_succ]; omega, ?_⟩
      rw [dd_succ]; congr 3 <;> omega

theorem T_mod_two (v r c e : ℕ) (hv : 1 ≤ v) (he : e ∈ T v r c) : e % 2 = (r + c) % 2 := by
  simp only [T, Finset.mem_image] at he
  obtain ⟨y, -, rfl⟩ := he
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  unfold dd
  have h3 : (y + r + c) % (2 * 2 ^ w) % 2 = (y + r + c) % 2 := Nat.mod_mul_right_mod _ _ _
  rw [Nat.xor_mod_two_eq, pow_succ']
  omega

theorem T_zero (r c : ℕ) : T 0 r c = {0} := by
  ext x; simp [T, dd, Nat.mod_one]

theorem card_T_succ (v r c : ℕ) (hc : c ≤ 1) :
    (T (v + 1) r c).card =
      if r % 2 = c then (T v (r / 2) c).card
      else if v = 0 then 1 else (T v (r / 2) 0).card + (T v (r / 2) 1).card := by
  rw [T_succ, Finset.card_image_of_injective _ (by intro a b h; simp only at h; omega)]
  by_cases h : r % 2 = c
  · rw [if_pos h]
    have h0 : (0 + r % 2 + c) / 2 = c := by omega
    have h1 : (1 + r % 2 + c) / 2 = c := by omega
    rw [h0, h1, Finset.union_self]
  · rw [if_neg h]
    have h0 : (0 + r % 2 + c) / 2 = 0 := by omega
    have h1 : (1 + r % 2 + c) / 2 = 1 := by omega
    rw [h0, h1]
    by_cases hv : v = 0
    · subst hv; simp [T_zero]
    · rw [if_neg hv]
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro e h0 h1
      have a := T_mod_two v (r / 2) 0 e (by omega) h0
      have b := T_mod_two v (r / 2) 1 e (by omega) h1
      omega

def stepB (b : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := if b = 0 then (s.1, s.1 + s.2) else (s.1 + s.2, s.2)

def st : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | 1, _ => (1, 1)
  | v + 2, r => stepB (r % 2) (st (v + 1) (r / 2))

theorem card_T (v : ℕ) : ∀ r, (T v r 0).card = (st v r).1 ∧ (T v r 1).card = (st v r).2 := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro r
    match v, ih with
    | 0, _ => simp [T_zero, st]
    | 1, _ =>
      have a := card_T_succ 0 r 0 (by omega)
      have b := card_T_succ 0 r 1 (by omega)
      simp only [T_zero, st] at a b ⊢
      constructor <;> split_ifs at a b <;> simp_all
    | v + 2, ih =>
      have ih' := ih (v + 1) (by omega) (r / 2)
      have a : (T (v + 2) r 0).card = _ := card_T_succ (v + 1) r 0 (by omega)
      have b : (T (v + 2) r 1).card = _ := card_T_succ (v + 1) r 1 (by omega)
      simp only [st, stepB]
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h] at a b ⊢ <;> omega



open IOM

theorem str_succ (v a : ℕ) : str (v + 1) a = str v (a / 2) ++ [a.testBit 0] := by
  unfold str
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append]
  congr 1
  · apply List.ofFn_inj.mpr
    funext i
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Nat.testBit_div_two]
    congr 1
    omega
  · simp

theorem length_str (v a : ℕ) : (str v a).length = v := by simp [str]

theorem int_append_singleton (Y : Bits) (b : Bool) : int (Y ++ [b]) = 2 * int Y + b.toNat := by
  simp [int]

theorem int_nil : int [] = 0 := rfl

theorem int_str (v a : ℕ) (h : a < 2 ^ v) : int (str v a) = a := by
  induction v generalizing a with
  | zero => simp [str, int_nil] at *; omega
  | succ v ih =>
    rw [str_succ, int_append_singleton, ih (a / 2) (by rw [pow_succ] at h; omega)]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h' | h' <;> simp [h'] <;> omega

theorem str_int (Y : Bits) : str Y.length (int Y) = Y := by
  induction Y using List.reverseRecOn with
  | nil => simp [str]
  | append_singleton Y b ih =>
    rw [List.length_append, List.length_singleton, str_succ, int_append_singleton]
    have : (2 * int Y + b.toNat) / 2 = int Y := by cases b <;> simp <;> omega
    rw [this, ih]
    congr 1
    rw [Nat.testBit_zero]
    cases b <;> simp [Nat.add_mod]

theorem int_lt (Y : Bits) : int Y < 2 ^ Y.length := by
  induction Y using List.reverseRecOn with
  | nil => simp [int_nil]
  | append_singleton Y b ih =>
    rw [List.length_append, List.length_singleton, int_append_singleton, pow_succ]
    cases b <;> simp <;> omega

theorem str_inj {v a b : ℕ} (ha : a < 2 ^ v) (hb : b < 2 ^ v) (h : str v a = str v b) : a = b := by
  rw [← int_str v a ha, ← int_str v b hb, h]

theorem str_xor (v a b : ℕ) : xorBits (str v a) (str v b) = str v (a ^^^ b) := by
  induction v generalizing a b with
  | zero => simp [str, xorBits]
  | succ v ih =>
    rw [str_succ, str_succ, str_succ]
    unfold xorBits at *
    rw [List.zipWith_append (by simp [length_str]), ih, Nat.xor_div_two]
    simp only [Nat.testBit_xor]
    rfl

theorem carrySetCard_eq (v r : ℕ) : carrySetCard v r = (T v r 0).card := by
  unfold carrySetCard
  have : {D : Bits | ∃ Y : Bits, Y.length = v ∧ D = xorBits (str v ((int Y + r) % 2 ^ v)) Y} =
      str v '' (↑(T v r 0) : Set ℕ) := by
    ext D
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, T, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨_, ⟨int Y, hY ▸ int_lt Y, rfl⟩, ?_⟩
      have := str_int Y
      rw [hY] at this
      have h2 : str v (dd v r 0 (int Y)) =
          xorBits (str v ((int Y + r) % 2 ^ v)) (str v (int Y)) := by rw [str_xor]; simp [dd]
      rw [h2, this]
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨str v y, length_str v y, ?_⟩
      rw [int_str v y hy, str_xor]
      simp [dd]
  rw [this, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro a ha b hb h
  simp only [Finset.mem_coe, T, Finset.mem_image, Finset.mem_range] at ha hb
  obtain ⟨y, hy, rfl⟩ := ha
  obtain ⟨y', hy', rfl⟩ := hb
  exact str_inj (Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) hy)
    (Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) hy') h

theorem alpha_eq (r : ℕ) : alpha r = (st 32 r).1 := by
  unfold alpha
  rw [carrySetCard_eq]; exact (card_T 32 r).1



theorem st_succ2 (v r : ℕ) : st (v + 2) r = stepB (r % 2) (st (v + 1) (r / 2)) := rfl

theorem st_bound (n : ℕ) : ∀ r, 1 ≤ (st (n + 1) r).1 ∧ 1 ≤ (st (n + 1) r).2 ∧
    (st (n + 1) r).1 ≤ Nat.fib (n + 2) ∧ (st (n + 1) r).2 ≤ Nat.fib (n + 2) ∧
    (st (n + 1) r).1 + (st (n + 1) r).2 ≤ Nat.fib (n + 3) := by
  induction n with
  | zero => intro r; simp [st, Nat.fib_add_two]
  | succ n ih =>
    intro r
    have h := ih (r / 2)
    have e1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have e2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have e3 : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    rw [st_succ2]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> simp only [stepB, hr] <;> simp <;> omega

theorem alpha_le (r : ℕ) : alpha r ≤ 3524578 := by
  rw [alpha_eq]
  have h := (st_bound 31 r).2.2.1
  have h' : Nat.fib 33 = 3524578 := by decide +kernel
  simpa [h'] using h

def Alt (v r : ℕ) : Prop := ∀ i, i + 2 < v → r.testBit i ≠ r.testBit (i + 1)

theorem stepB_zero (s : ℕ × ℕ) : stepB 0 s = (s.1, s.1 + s.2) := by simp [stepB]
theorem stepB_one (s : ℕ × ℕ) : stepB 1 s = (s.1 + s.2, s.2) := by simp [stepB]

theorem extremal (n : ℕ) : ∀ r, (st (n + 2) r).1 + (st (n + 2) r).2 = Nat.fib (n + 4) →
    Alt (n + 2) r ∧
    ((st (n + 2) r = (Nat.fib (n + 3), Nat.fib (n + 2)) ∧ r % 2 = 1) ∨
     (st (n + 2) r = (Nat.fib (n + 2), Nat.fib (n + 3)) ∧ r % 2 = 0)) := by
  induction n with
  | zero =>
    intro r hr
    refine ⟨fun i hi => by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;>
      simp [st_succ2, st, stepB, h, Nat.fib_add_two]
  | succ n ih =>
    intro r hr
    have hb := st_bound (n + 1) (r / 2)
    have e1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have e2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have e3 : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    have e4 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
    change Alt (n + 3) r ∧
      ((st (n + 3) r = (Nat.fib (n + 4), Nat.fib (n + 3)) ∧ r % 2 = 1) ∨
       (st (n + 3) r = (Nat.fib (n + 3), Nat.fib (n + 4)) ∧ r % 2 = 0))
    change (st (n + 3) r).1 + (st (n + 3) r).2 = Nat.fib (n + 5) at hr
    change 1 ≤ (st (n + 2) (r / 2)).1 ∧ 1 ≤ (st (n + 2) (r / 2)).2 ∧
      (st (n + 2) (r / 2)).1 ≤ Nat.fib (n + 3) ∧ (st (n + 2) (r / 2)).2 ≤ Nat.fib (n + 3) ∧
      (st (n + 2) (r / 2)).1 + (st (n + 2) (r / 2)).2 ≤ Nat.fib (n + 4) at hb
    have hst : st (n + 3) r = stepB (r % 2) (st (n + 2) (r / 2)) := rfl
    rw [hst] at hr ⊢
    have key : (st (n + 2) (r / 2)).1 + (st (n + 2) (r / 2)).2 = Nat.fib (n + 4) →
        Alt (n + 2) (r / 2) ∧
        (((st (n + 2) (r / 2)).1 = Nat.fib (n + 3) ∧ (st (n + 2) (r / 2)).2 = Nat.fib (n + 2) ∧
            (r / 2) % 2 = 1) ∨
         ((st (n + 2) (r / 2)).1 = Nat.fib (n + 2) ∧ (st (n + 2) (r / 2)).2 = Nat.fib (n + 3) ∧
            (r / 2) % 2 = 0)) := by
      intro hs
      obtain ⟨a, b | b⟩ := ih (r / 2) hs
      · exact ⟨a, Or.inl ⟨by rw [b.1], by rw [b.1], b.2⟩⟩
      · exact ⟨a, Or.inr ⟨by rw [b.1], by rw [b.1], b.2⟩⟩
    have altstep : ∀ b : ℕ, Alt (n + 2) (r / 2) → (r % 2 = b) → ((r / 2) % 2 ≠ b) →
        Alt (n + 3) r := by
      intro b ha h1 h2 i hi
      rcases i with _ | i
      · rw [Nat.testBit_zero, Nat.testBit_succ, Nat.testBit_zero]
        intro hc
        have : (decide (r % 2 = 1)) = decide (r / 2 % 2 = 1) := hc
        rw [decide_eq_decide] at this
        omega
      · rw [Nat.testBit_succ, Nat.testBit_succ r (i + 1)]
        exact ha i (by omega)
    have fpos : Nat.fib (n + 2) < Nat.fib (n + 3) := by omega
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · rw [h, stepB_zero] at hr
      obtain ⟨ha, hc⟩ := key (by dsimp only at hr; omega)
      rcases hc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · refine ⟨altstep 0 ha h (by omega), Or.inr ⟨?_, h⟩⟩
        rw [h, stepB_zero, c1, c2]; ext <;> simp [e2] <;> omega
      · dsimp only at hr; omega
    · rw [h, stepB_one] at hr
      obtain ⟨ha, hc⟩ := key (by dsimp only at hr; omega)
      rcases hc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · dsimp only at hr; omega
      · refine ⟨altstep 1 ha h (by omega), Or.inl ⟨?_, h⟩⟩
        rw [h, stepB_one, c1, c2]; ext <;> simp [e2] <;> omega



theorem ne_flip (a b : Bool) (h : a ≠ b) : b = !a := by cases a <;> cases b <;> simp_all

theorem testBit_high (r : ℕ) (hr : r < 2 ^ 32) (i : ℕ) (hi : 32 ≤ i) : r.testBit i = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hi))

theorem bits_four (r : ℕ) (hr : r < 2 ^ 32) (h0 : r.testBit 0 = true)
    (halt : ∀ i, i + 2 < 31 → r.testBit (i + 1) ≠ r.testBit (i + 2)) :
    r ∈ ({0x2aaaaaab, 0xaaaaaaab, 0x55555555, 0xd5555555} : Finset ℕ) := by
  have a0 : r.testBit 1 ≠ r.testBit 2 := halt 0 (by norm_num)
  have a1 : r.testBit 2 ≠ r.testBit 3 := halt 1 (by norm_num)
  have a2 : r.testBit 3 ≠ r.testBit 4 := halt 2 (by norm_num)
  have a3 : r.testBit 4 ≠ r.testBit 5 := halt 3 (by norm_num)
  have a4 : r.testBit 5 ≠ r.testBit 6 := halt 4 (by norm_num)
  have a5 : r.testBit 6 ≠ r.testBit 7 := halt 5 (by norm_num)
  have a6 : r.testBit 7 ≠ r.testBit 8 := halt 6 (by norm_num)
  have a7 : r.testBit 8 ≠ r.testBit 9 := halt 7 (by norm_num)
  have a8 : r.testBit 9 ≠ r.testBit 10 := halt 8 (by norm_num)
  have a9 : r.testBit 10 ≠ r.testBit 11 := halt 9 (by norm_num)
  have a10 : r.testBit 11 ≠ r.testBit 12 := halt 10 (by norm_num)
  have a11 : r.testBit 12 ≠ r.testBit 13 := halt 11 (by norm_num)
  have a12 : r.testBit 13 ≠ r.testBit 14 := halt 12 (by norm_num)
  have a13 : r.testBit 14 ≠ r.testBit 15 := halt 13 (by norm_num)
  have a14 : r.testBit 15 ≠ r.testBit 16 := halt 14 (by norm_num)
  have a15 : r.testBit 16 ≠ r.testBit 17 := halt 15 (by norm_num)
  have a16 : r.testBit 17 ≠ r.testBit 18 := halt 16 (by norm_num)
  have a17 : r.testBit 18 ≠ r.testBit 19 := halt 17 (by norm_num)
  have a18 : r.testBit 19 ≠ r.testBit 20 := halt 18 (by norm_num)
  have a19 : r.testBit 20 ≠ r.testBit 21 := halt 19 (by norm_num)
  have a20 : r.testBit 21 ≠ r.testBit 22 := halt 20 (by norm_num)
  have a21 : r.testBit 22 ≠ r.testBit 23 := halt 21 (by norm_num)
  have a22 : r.testBit 23 ≠ r.testBit 24 := halt 22 (by norm_num)
  have a23 : r.testBit 24 ≠ r.testBit 25 := halt 23 (by norm_num)
  have a24 : r.testBit 25 ≠ r.testBit 26 := halt 24 (by norm_num)
  have a25 : r.testBit 26 ≠ r.testBit 27 := halt 25 (by norm_num)
  have a26 : r.testBit 27 ≠ r.testBit 28 := halt 26 (by norm_num)
  have a27 : r.testBit 28 ≠ r.testBit 29 := halt 27 (by norm_num)
  have a28 : r.testBit 29 ≠ r.testBit 30 := halt 28 (by norm_num)
  cases hb1 : r.testBit 1 <;> cases hb31 : r.testBit 31
  · have x0 := h0
    have x1 := hb1
    have x31 := hb31
    have x2 : r.testBit 2 = true := by rw [ne_flip _ _ a0, x1]; rfl
    have x3 : r.testBit 3 = false := by rw [ne_flip _ _ a1, x2]; rfl
    have x4 : r.testBit 4 = true := by rw [ne_flip _ _ a2, x3]; rfl
    have x5 : r.testBit 5 = false := by rw [ne_flip _ _ a3, x4]; rfl
    have x6 : r.testBit 6 = true := by rw [ne_flip _ _ a4, x5]; rfl
    have x7 : r.testBit 7 = false := by rw [ne_flip _ _ a5, x6]; rfl
    have x8 : r.testBit 8 = true := by rw [ne_flip _ _ a6, x7]; rfl
    have x9 : r.testBit 9 = false := by rw [ne_flip _ _ a7, x8]; rfl
    have x10 : r.testBit 10 = true := by rw [ne_flip _ _ a8, x9]; rfl
    have x11 : r.testBit 11 = false := by rw [ne_flip _ _ a9, x10]; rfl
    have x12 : r.testBit 12 = true := by rw [ne_flip _ _ a10, x11]; rfl
    have x13 : r.testBit 13 = false := by rw [ne_flip _ _ a11, x12]; rfl
    have x14 : r.testBit 14 = true := by rw [ne_flip _ _ a12, x13]; rfl
    have x15 : r.testBit 15 = false := by rw [ne_flip _ _ a13, x14]; rfl
    have x16 : r.testBit 16 = true := by rw [ne_flip _ _ a14, x15]; rfl
    have x17 : r.testBit 17 = false := by rw [ne_flip _ _ a15, x16]; rfl
    have x18 : r.testBit 18 = true := by rw [ne_flip _ _ a16, x17]; rfl
    have x19 : r.testBit 19 = false := by rw [ne_flip _ _ a17, x18]; rfl
    have x20 : r.testBit 20 = true := by rw [ne_flip _ _ a18, x19]; rfl
    have x21 : r.testBit 21 = false := by rw [ne_flip _ _ a19, x20]; rfl
    have x22 : r.testBit 22 = true := by rw [ne_flip _ _ a20, x21]; rfl
    have x23 : r.testBit 23 = false := by rw [ne_flip _ _ a21, x22]; rfl
    have x24 : r.testBit 24 = true := by rw [ne_flip _ _ a22, x23]; rfl
    have x25 : r.testBit 25 = false := by rw [ne_flip _ _ a23, x24]; rfl
    have x26 : r.testBit 26 = true := by rw [ne_flip _ _ a24, x25]; rfl
    have x27 : r.testBit 27 = false := by rw [ne_flip _ _ a25, x26]; rfl
    have x28 : r.testBit 28 = true := by rw [ne_flip _ _ a26, x27]; rfl
    have x29 : r.testBit 29 = false := by rw [ne_flip _ _ a27, x28]; rfl
    have x30 : r.testBit 30 = true := by rw [ne_flip _ _ a28, x29]; rfl
    have hh : r = 0x55555555 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 32
      · interval_cases i
        · exact x0.trans (by decide)
        · exact x1.trans (by decide)
        · exact x2.trans (by decide)
        · exact x3.trans (by decide)
        · exact x4.trans (by decide)
        · exact x5.trans (by decide)
        · exact x6.trans (by decide)
        · exact x7.trans (by decide)
        · exact x8.trans (by decide)
        · exact x9.trans (by decide)
        · exact x10.trans (by decide)
        · exact x11.trans (by decide)
        · exact x12.trans (by decide)
        · exact x13.trans (by decide)
        · exact x14.trans (by decide)
        · exact x15.trans (by decide)
        · exact x16.trans (by decide)
        · exact x17.trans (by decide)
        · exact x18.trans (by decide)
        · exact x19.trans (by decide)
        · exact x20.trans (by decide)
        · exact x21.trans (by decide)
        · exact x22.trans (by decide)
        · exact x23.trans (by decide)
        · exact x24.trans (by decide)
        · exact x25.trans (by decide)
        · exact x26.trans (by decide)
        · exact x27.trans (by decide)
        · exact x28.trans (by decide)
        · exact x29.trans (by decide)
        · exact x30.trans (by decide)
        · exact x31.trans (by decide)
      · rw [testBit_high r hr i (by omega), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : (0x55555555 : ℕ) < 2 ^ 32) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hh]
  · have x0 := h0
    have x1 := hb1
    have x31 := hb31
    have x2 : r.testBit 2 = true := by rw [ne_flip _ _ a0, x1]; rfl
    have x3 : r.testBit 3 = false := by rw [ne_flip _ _ a1, x2]; rfl
    have x4 : r.testBit 4 = true := by rw [ne_flip _ _ a2, x3]; rfl
    have x5 : r.testBit 5 = false := by rw [ne_flip _ _ a3, x4]; rfl
    have x6 : r.testBit 6 = true := by rw [ne_flip _ _ a4, x5]; rfl
    have x7 : r.testBit 7 = false := by rw [ne_flip _ _ a5, x6]; rfl
    have x8 : r.testBit 8 = true := by rw [ne_flip _ _ a6, x7]; rfl
    have x9 : r.testBit 9 = false := by rw [ne_flip _ _ a7, x8]; rfl
    have x10 : r.testBit 10 = true := by rw [ne_flip _ _ a8, x9]; rfl
    have x11 : r.testBit 11 = false := by rw [ne_flip _ _ a9, x10]; rfl
    have x12 : r.testBit 12 = true := by rw [ne_flip _ _ a10, x11]; rfl
    have x13 : r.testBit 13 = false := by rw [ne_flip _ _ a11, x12]; rfl
    have x14 : r.testBit 14 = true := by rw [ne_flip _ _ a12, x13]; rfl
    have x15 : r.testBit 15 = false := by rw [ne_flip _ _ a13, x14]; rfl
    have x16 : r.testBit 16 = true := by rw [ne_flip _ _ a14, x15]; rfl
    have x17 : r.testBit 17 = false := by rw [ne_flip _ _ a15, x16]; rfl
    have x18 : r.testBit 18 = true := by rw [ne_flip _ _ a16, x17]; rfl
    have x19 : r.testBit 19 = false := by rw [ne_flip _ _ a17, x18]; rfl
    have x20 : r.testBit 20 = true := by rw [ne_flip _ _ a18, x19]; rfl
    have x21 : r.testBit 21 = false := by rw [ne_flip _ _ a19, x20]; rfl
    have x22 : r.testBit 22 = true := by rw [ne_flip _ _ a20, x21]; rfl
    have x23 : r.testBit 23 = false := by rw [ne_flip _ _ a21, x22]; rfl
    have x24 : r.testBit 24 = true := by rw [ne_flip _ _ a22, x23]; rfl
    have x25 : r.testBit 25 = false := by rw [ne_flip _ _ a23, x24]; rfl
    have x26 : r.testBit 26 = true := by rw [ne_flip _ _ a24, x25]; rfl
    have x27 : r.testBit 27 = false := by rw [ne_flip _ _ a25, x26]; rfl
    have x28 : r.testBit 28 = true := by rw [ne_flip _ _ a26, x27]; rfl
    have x29 : r.testBit 29 = false := by rw [ne_flip _ _ a27, x28]; rfl
    have x30 : r.testBit 30 = true := by rw [ne_flip _ _ a28, x29]; rfl
    have hh : r = 0xd5555555 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 32
      · interval_cases i
        · exact x0.trans (by decide)
        · exact x1.trans (by decide)
        · exact x2.trans (by decide)
        · exact x3.trans (by decide)
        · exact x4.trans (by decide)
        · exact x5.trans (by decide)
        · exact x6.trans (by decide)
        · exact x7.trans (by decide)
        · exact x8.trans (by decide)
        · exact x9.trans (by decide)
        · exact x10.trans (by decide)
        · exact x11.trans (by decide)
        · exact x12.trans (by decide)
        · exact x13.trans (by decide)
        · exact x14.trans (by decide)
        · exact x15.trans (by decide)
        · exact x16.trans (by decide)
        · exact x17.trans (by decide)
        · exact x18.trans (by decide)
        · exact x19.trans (by decide)
        · exact x20.trans (by decide)
        · exact x21.trans (by decide)
        · exact x22.trans (by decide)
        · exact x23.trans (by decide)
        · exact x24.trans (by decide)
        · exact x25.trans (by decide)
        · exact x26.trans (by decide)
        · exact x27.trans (by decide)
        · exact x28.trans (by decide)
        · exact x29.trans (by decide)
        · exact x30.trans (by decide)
        · exact x31.trans (by decide)
      · rw [testBit_high r hr i (by omega), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : (0xd5555555 : ℕ) < 2 ^ 32) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hh]
  · have x0 := h0
    have x1 := hb1
    have x31 := hb31
    have x2 : r.testBit 2 = false := by rw [ne_flip _ _ a0, x1]; rfl
    have x3 : r.testBit 3 = true := by rw [ne_flip _ _ a1, x2]; rfl
    have x4 : r.testBit 4 = false := by rw [ne_flip _ _ a2, x3]; rfl
    have x5 : r.testBit 5 = true := by rw [ne_flip _ _ a3, x4]; rfl
    have x6 : r.testBit 6 = false := by rw [ne_flip _ _ a4, x5]; rfl
    have x7 : r.testBit 7 = true := by rw [ne_flip _ _ a5, x6]; rfl
    have x8 : r.testBit 8 = false := by rw [ne_flip _ _ a6, x7]; rfl
    have x9 : r.testBit 9 = true := by rw [ne_flip _ _ a7, x8]; rfl
    have x10 : r.testBit 10 = false := by rw [ne_flip _ _ a8, x9]; rfl
    have x11 : r.testBit 11 = true := by rw [ne_flip _ _ a9, x10]; rfl
    have x12 : r.testBit 12 = false := by rw [ne_flip _ _ a10, x11]; rfl
    have x13 : r.testBit 13 = true := by rw [ne_flip _ _ a11, x12]; rfl
    have x14 : r.testBit 14 = false := by rw [ne_flip _ _ a12, x13]; rfl
    have x15 : r.testBit 15 = true := by rw [ne_flip _ _ a13, x14]; rfl
    have x16 : r.testBit 16 = false := by rw [ne_flip _ _ a14, x15]; rfl
    have x17 : r.testBit 17 = true := by rw [ne_flip _ _ a15, x16]; rfl
    have x18 : r.testBit 18 = false := by rw [ne_flip _ _ a16, x17]; rfl
    have x19 : r.testBit 19 = true := by rw [ne_flip _ _ a17, x18]; rfl
    have x20 : r.testBit 20 = false := by rw [ne_flip _ _ a18, x19]; rfl
    have x21 : r.testBit 21 = true := by rw [ne_flip _ _ a19, x20]; rfl
    have x22 : r.testBit 22 = false := by rw [ne_flip _ _ a20, x21]; rfl
    have x23 : r.testBit 23 = true := by rw [ne_flip _ _ a21, x22]; rfl
    have x24 : r.testBit 24 = false := by rw [ne_flip _ _ a22, x23]; rfl
    have x25 : r.testBit 25 = true := by rw [ne_flip _ _ a23, x24]; rfl
    have x26 : r.testBit 26 = false := by rw [ne_flip _ _ a24, x25]; rfl
    have x27 : r.testBit 27 = true := by rw [ne_flip _ _ a25, x26]; rfl
    have x28 : r.testBit 28 = false := by rw [ne_flip _ _ a26, x27]; rfl
    have x29 : r.testBit 29 = true := by rw [ne_flip _ _ a27, x28]; rfl
    have x30 : r.testBit 30 = false := by rw [ne_flip _ _ a28, x29]; rfl
    have hh : r = 0x2aaaaaab := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 32
      · interval_cases i
        · exact x0.trans (by decide)
        · exact x1.trans (by decide)
        · exact x2.trans (by decide)
        · exact x3.trans (by decide)
        · exact x4.trans (by decide)
        · exact x5.trans (by decide)
        · exact x6.trans (by decide)
        · exact x7.trans (by decide)
        · exact x8.trans (by decide)
        · exact x9.trans (by decide)
        · exact x10.trans (by decide)
        · exact x11.trans (by decide)
        · exact x12.trans (by decide)
        · exact x13.trans (by decide)
        · exact x14.trans (by decide)
        · exact x15.trans (by decide)
        · exact x16.trans (by decide)
        · exact x17.trans (by decide)
        · exact x18.trans (by decide)
        · exact x19.trans (by decide)
        · exact x20.trans (by decide)
        · exact x21.trans (by decide)
        · exact x22.trans (by decide)
        · exact x23.trans (by decide)
        · exact x24.trans (by decide)
        · exact x25.trans (by decide)
        · exact x26.trans (by decide)
        · exact x27.trans (by decide)
        · exact x28.trans (by decide)
        · exact x29.trans (by decide)
        · exact x30.trans (by decide)
        · exact x31.trans (by decide)
      · rw [testBit_high r hr i (by omega), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : (0x2aaaaaab : ℕ) < 2 ^ 32) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hh]
  · have x0 := h0
    have x1 := hb1
    have x31 := hb31
    have x2 : r.testBit 2 = false := by rw [ne_flip _ _ a0, x1]; rfl
    have x3 : r.testBit 3 = true := by rw [ne_flip _ _ a1, x2]; rfl
    have x4 : r.testBit 4 = false := by rw [ne_flip _ _ a2, x3]; rfl
    have x5 : r.testBit 5 = true := by rw [ne_flip _ _ a3, x4]; rfl
    have x6 : r.testBit 6 = false := by rw [ne_flip _ _ a4, x5]; rfl
    have x7 : r.testBit 7 = true := by rw [ne_flip _ _ a5, x6]; rfl
    have x8 : r.testBit 8 = false := by rw [ne_flip _ _ a6, x7]; rfl
    have x9 : r.testBit 9 = true := by rw [ne_flip _ _ a7, x8]; rfl
    have x10 : r.testBit 10 = false := by rw [ne_flip _ _ a8, x9]; rfl
    have x11 : r.testBit 11 = true := by rw [ne_flip _ _ a9, x10]; rfl
    have x12 : r.testBit 12 = false := by rw [ne_flip _ _ a10, x11]; rfl
    have x13 : r.testBit 13 = true := by rw [ne_flip _ _ a11, x12]; rfl
    have x14 : r.testBit 14 = false := by rw [ne_flip _ _ a12, x13]; rfl
    have x15 : r.testBit 15 = true := by rw [ne_flip _ _ a13, x14]; rfl
    have x16 : r.testBit 16 = false := by rw [ne_flip _ _ a14, x15]; rfl
    have x17 : r.testBit 17 = true := by rw [ne_flip _ _ a15, x16]; rfl
    have x18 : r.testBit 18 = false := by rw [ne_flip _ _ a16, x17]; rfl
    have x19 : r.testBit 19 = true := by rw [ne_flip _ _ a17, x18]; rfl
    have x20 : r.testBit 20 = false := by rw [ne_flip _ _ a18, x19]; rfl
    have x21 : r.testBit 21 = true := by rw [ne_flip _ _ a19, x20]; rfl
    have x22 : r.testBit 22 = false := by rw [ne_flip _ _ a20, x21]; rfl
    have x23 : r.testBit 23 = true := by rw [ne_flip _ _ a21, x22]; rfl
    have x24 : r.testBit 24 = false := by rw [ne_flip _ _ a22, x23]; rfl
    have x25 : r.testBit 25 = true := by rw [ne_flip _ _ a23, x24]; rfl
    have x26 : r.testBit 26 = false := by rw [ne_flip _ _ a24, x25]; rfl
    have x27 : r.testBit 27 = true := by rw [ne_flip _ _ a25, x26]; rfl
    have x28 : r.testBit 28 = false := by rw [ne_flip _ _ a26, x27]; rfl
    have x29 : r.testBit 29 = true := by rw [ne_flip _ _ a27, x28]; rfl
    have x30 : r.testBit 30 = false := by rw [ne_flip _ _ a28, x29]; rfl
    have hh : r = 0xaaaaaaab := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 32
      · interval_cases i
        · exact x0.trans (by decide)
        · exact x1.trans (by decide)
        · exact x2.trans (by decide)
        · exact x3.trans (by decide)
        · exact x4.trans (by decide)
        · exact x5.trans (by decide)
        · exact x6.trans (by decide)
        · exact x7.trans (by decide)
        · exact x8.trans (by decide)
        · exact x9.trans (by decide)
        · exact x10.trans (by decide)
        · exact x11.trans (by decide)
        · exact x12.trans (by decide)
        · exact x13.trans (by decide)
        · exact x14.trans (by decide)
        · exact x15.trans (by decide)
        · exact x16.trans (by decide)
        · exact x17.trans (by decide)
        · exact x18.trans (by decide)
        · exact x19.trans (by decide)
        · exact x20.trans (by decide)
        · exact x21.trans (by decide)
        · exact x22.trans (by decide)
        · exact x23.trans (by decide)
        · exact x24.trans (by decide)
        · exact x25.trans (by decide)
        · exact x26.trans (by decide)
        · exact x27.trans (by decide)
        · exact x28.trans (by decide)
        · exact x29.trans (by decide)
        · exact x30.trans (by decide)
        · exact x31.trans (by decide)
      · rw [testBit_high r hr i (by omega), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : (0xaaaaaaab : ℕ) < 2 ^ 32) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hh]



theorem alpha_eq_max_iff (r : ℕ) (hr : r < 2 ^ 32) :
    alpha r = 3524578 ↔ r ∈ ({0x2aaaaaab, 0xaaaaaaab, 0x55555555, 0xd5555555} : Finset ℕ) := by
  constructor
  · intro h
    rw [alpha_eq] at h
    have hb := st_bound 30 (r / 2)
    have e : Nat.fib 32 = 2178309 := by decide +kernel
    have e' : Nat.fib 33 = 3524578 := by decide +kernel
    have hst : st 32 r = stepB (r % 2) (st 31 (r / 2)) := rfl
    rw [hst] at h
    change 1 ≤ (st 31 (r / 2)).1 ∧ 1 ≤ (st 31 (r / 2)).2 ∧ (st 31 (r / 2)).1 ≤ Nat.fib 32 ∧
      (st 31 (r / 2)).2 ≤ Nat.fib 32 ∧ (st 31 (r / 2)).1 + (st 31 (r / 2)).2 ≤ Nat.fib 33 at hb
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h0
    · rw [h0, stepB_zero] at h; dsimp only at h; omega
    · rw [h0, stepB_one] at h; dsimp only at h
      have hsum : (st 31 (r / 2)).1 + (st 31 (r / 2)).2 = Nat.fib 33 := by omega
      have hx := (extremal 29 (r / 2) hsum).1
      apply bits_four r hr (by rw [Nat.testBit_zero]; simp [h0])
      intro i hi
      have := hx i (by omega)
      rwa [← Nat.testBit_succ, ← Nat.testBit_succ] at this
  · intro h
    rw [alpha_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem alphaMax_eq' : alphaMax = 3524578 := by
  apply le_antisymm
  · exact Finset.sup_le fun r _ => alpha_le r
  · have : alpha 0x2aaaaaab = 3524578 := (alpha_eq_max_iff _ (by norm_num)).2 (by decide)
    rw [← this]
    exact Finset.le_sup (f := alpha) (Finset.mem_range.2 (by norm_num))



/-! ## Table 1 (right): bounds over `r ≤ H` -/

theorem alphaMax_eq_dev :
    alphaMax = 3524578 ∧
      ∀ r ≤ 2 ^ 32 - 1, alpha r = alphaMax ↔
        r ∈ ({0x2aaaaaab, 0xaaaaaaab, 0x55555555, 0xd5555555} : Finset ℕ) := by
  rw [alphaMax_eq']
  refine ⟨rfl, fun r hr => alpha_eq_max_iff r (by omega)⟩

end IOM.Alpha

open IOM in
theorem solution :
    alphaMax = 3524578 ∧
      ∀ r ≤ 2 ^ 32 - 1, alpha r = alphaMax ↔
        r ∈ ({0x2aaaaaab, 0xaaaaaaab, 0x55555555, 0xd5555555} : Finset ℕ) :=
  IOM.Alpha.alphaMax_eq_dev
