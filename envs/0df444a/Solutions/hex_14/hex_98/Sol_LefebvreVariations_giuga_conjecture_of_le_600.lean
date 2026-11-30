-- Prove2me | solution 1 for LefebvreVariations.giuga_conjecture_of_le_600
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:20:17.895019+00:00
-- url     : https://prove2.me/submissions/d1e2105e-aa63-4f39-a81a-1ce2a1c15d53

import Mathlib

/-- binary modular exponentiation with fuel -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
      if e = 0 then 1 % m
      else if e % 2 = 1 then (b % m) * pm m f (b * b % m) (e / 2) % m
      else pm m f (b * b % m) (e / 2)

lemma pm_eq (m : ℕ) : ∀ (f b e : ℕ), e < 2 ^ f → pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e he; simp at he; subst he; simp [pm]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    simp only [pm]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ he2]
      conv_rhs => rw [← Nat.div_add_mod e 2, h1, pow_add, pow_mul, pow_one]
      conv_rhs => rw [show (b ^ 2) ^ (e / 2) * b = b * (b * b) ^ (e / 2) by ring, Nat.mul_mod,
        Nat.pow_mod, Nat.mul_mod b b]
      rw [← Nat.mul_mod b b]
    · have h2 : e % 2 = 0 := by omega
      rw [ih _ _ he2]
      conv_rhs => rw [← Nat.div_add_mod e 2, h2, add_zero, pow_mul]
      rw [sq, Nat.pow_mod (b * b)]

def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && (List.range' 2 (n - 2)).all (fun d => n % d != 0)

lemma isPrimeB_sound (n : ℕ) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm hmn hdvd => ?_⟩
  exact h.2 m ⟨hm, by omega⟩ (Nat.mod_eq_zero_of_dvd hdvd)

lemma gcheck2 : (List.range' 2 150).all (fun n => isPrimeB n ||
    ((∑ k ∈ Finset.Icc 1 (n - 1), k ^ (n - 1) % n) % n != n - 1)) = true := by
  decide +kernel

lemma gcheck152 : (List.range' 152 150).all (fun n => isPrimeB n ||
    ((∑ k ∈ Finset.Icc 1 (n - 1), k ^ (n - 1) % n) % n != n - 1)) = true := by
  decide +kernel

lemma gcheck302 : (List.range' 302 150).all (fun n => isPrimeB n ||
    ((∑ k ∈ Finset.Icc 1 (n - 1), k ^ (n - 1) % n) % n != n - 1)) = true := by
  decide +kernel

lemma gcheck452 : (List.range' 452 149).all (fun n => isPrimeB n ||
    ((∑ k ∈ Finset.Icc 1 (n - 1), k ^ (n - 1) % n) % n != n - 1)) = true := by
  decide +kernel


lemma gcheck (n : ℕ) (hn : 2 ≤ n) (hle : n ≤ 600) :
    (isPrimeB n || ((∑ k ∈ Finset.Icc 1 (n - 1), k ^ (n - 1) % n) % n != n - 1)) = true := by
  rcases (show n < 152 ∨ (152 ≤ n ∧ n < 302) ∨ (302 ≤ n ∧ n < 452) ∨ 452 ≤ n by omega) with h | h | h | h
  · exact List.all_eq_true.mp gcheck2 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp gcheck152 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp gcheck302 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp gcheck452 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

lemma neg_one_cast (n : ℕ) (hn : 1 ≤ n) : ((n - 1 : ℕ) : ZMod n) = -1 := by
  rw [Nat.cast_sub hn, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem solution (n : ℕ) (hn : 2 ≤ n) (hle : n ≤ 600) :
    Nat.Prime n ↔
      (∑ k ∈ Finset.Icc 1 (n - 1), (k : ZMod n) ^ (n - 1)) = (-1 : ZMod n) := by
  constructor
  · intro hp
    haveI := Fact.mk hp
    have hterm : ∀ k ∈ Finset.Icc 1 (n - 1), (k : ZMod n) ^ (n - 1) = 1 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      apply ZMod.pow_card_sub_one_eq_one
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      show n - 1 + 1 - 1 = n - 1 by omega, neg_one_cast n (by omega)]
  · intro hs
    by_contra hnp
    have hc := gcheck n hn hle
    have hb : isPrimeB n = false := by
      cases h : isPrimeB n
      · rfl
      · exact absurd (isPrimeB_sound n h) hnp
    rw [hb, Bool.false_or, bne_iff_ne, ne_eq] at hc
    apply hc
    rw [← Finset.sum_nat_mod]
    have : ((∑ k ∈ Finset.Icc 1 (n - 1), k ^ (n - 1) : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
      rw [neg_one_cast n (by omega), ← hs]; push_cast; rfl
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [this, Nat.mod_eq_of_lt (by omega)]
