-- Prove2me | solution 1 for GRH.quadratic_character_rectangles_at_23_29_59
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:50:53.471395+00:00
-- url     : https://prove2.me/submissions/546f1a41-589d-414b-9d51-4b8ca7c877f7

import Theorems.hex_5b.hex_ce.Thm_GRH_centered_lifted_integer_character_prefix_of_period_table
import Theorems.hex_98.hex_e2.Thm_GRH_dirichlet_rectangle_of_individual_prefix_table
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Theorems.hex_f0.hex_5f.Thm_GRH_dirichlet_rectangle_nonzero_iff_finite_grid
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open GRH.CharacterMoment

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private lemma rectangle (q Q M R : ℕ) [NeZero q] [Fact q.Prime] [NeZero Q]
    (hq : q ≠ 2) (hQ : q ∣ Q) (A : ℕ → ℤ) (u : ℕ → ℕ) (hzero : A 0 = -1)
    (hstep : ∀ i : Fin Q, let j := (i.val + 1) % Q
      A j = A i.val + if j.Coprime Q then quadraticChar (ZMod q) (j : ZMod q) else 0)
    (hmax : ∀ i : Fin Q, (A i.val).natAbs ≤ R)
    (hweights : GRH.DirichletPrefix.Table M 65536 6 7 u)
    (hbudget : 156 * mass Q M R (fun n => (A n).natAbs) u < 100 * 65536 * 1)
    (s : ℂ) (ha : 6/7 ≤ s.re) (hb : s.re ≤ 7/8) (hH : |s.im| ≤ 1) :
    DirichletCharacter.LFunction ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)) s ≠ 0 := by
  let χ : DirichletCharacter ℂ q := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  let ψ := DirichletCharacter.changeLevel hQ χ
  have hχ : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).2
    exact quadraticChar_ne_one (by simpa only [ZMod.ringChar_zmod_n] using hq)
  have hψ : ψ ≠ 1 := fun h => hχ ((DirichletCharacter.changeLevel_eq_one_iff hQ).1 h)
  have disk (n : ℕ) : ‖(∑ k ∈ Finset.range n, ψ ((k+1 : ℕ) : ZMod Q)) - 1‖ ≤
      (((A (n%Q)).natAbs : ℕ) : ℝ) / 1 := by
    change ‖(∑ k ∈ Finset.range n, DirichletCharacter.changeLevel hQ
      ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)) ((k+1 : ℕ) : ZMod Q)) - 1‖ ≤ _
    rw [GRH.centered_lifted_integer_character_prefix_of_period_table q Q hQ _ A hzero hstep,
      Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, div_one]
  have nonzero := GRH.dirichlet_rectangle_of_individual_prefix_table Q M R 65536 1 6 7 156 100 ψ hψ
    (fun n => (A n).natAbs) u (6/7) (7/8) 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by norm_num) (by norm_num) (by simpa only [Nat.cast_one] using disk) hmax hweights hbudget s ha hb hH
  intro hz
  have lift := DirichletCharacter.LFunction_changeLevel hQ χ (s := s) (.inl hχ)
  change DirichletCharacter.LFunction χ s = 0 at hz
  rw [hz, zero_mul] at lift
  exact nonzero lift

-- Signed, centered prefix sums on one complete period of each lifted character.
-- The constant term is -1. The proof below checks every increment, including wraparound.
private def prefix23Data : Array ℤ := #[
  -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1,
  -1, -2, -2, -3, -3, -4, -4, -4, -4, -3, -3, -2, -2, -1, -1, 0,
  0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1]
private def prefix23 (r : ℕ) : ℤ := (prefix23Data[r]?).getD 0

private def prefix29Data : Array ℤ := #[
  -1, 0, 0, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 2, 2, 1,
  1, 0, 0, -1, -1, -2, -2, -1, -1, 0, 0, -1, -1, -1, -1, -2,
  -2, -1, -1, 0, 0, -1, -1, -2, -2, -3, -3, -4, -4, -3, -3, -4,
  -4, -3, -3, -2, -2, -1, -1, -2, -2, -1]
private def prefix29 (r : ℕ) : ℤ := (prefix29Data[r]?).getD 0

private def prefix59Data : Array ℤ := #[
  -1, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0,
  0, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 3, 3, 2,
  2, 2, 2, 3, 3, 2, 2, 2, 2, 3, 3, 2, 2, 2, 2, 1,
  1, 2, 2, 2, 2, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1,
  1, 0, 0, -1, -1, -1, -1, 0, 0, -1, -1, -1, -1, -2, -2, -1,
  -1, -1, -1, -2, -2, -1, -1, -1, -1, -2, -2, -3, -3, -3, -3, -2,
  -2, -3, -3, -3, -3, -4, -4, -5, -5, -5, -5, -4, -4, -5, -5, -5,
  -5, -6, -6, -7, -7, -7, -7, -6, -6, -5, -5, -5, -5, -4, -4, -3,
  -3, -3, -3, -4, -4, -3, -3, -3, -3, -2, -2, -1, -1, -1, -1, 0,
  0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -2, -2, -3, -3, -3,
  -3, -4, -4, -3, -3, -3, -3, -2, -2, -1, -1, -1, -1, -2, -2, -1,
  -1, -1, -1, -2, -2, -1, -1, -1, -1, -2, -2, -3, -3, -3, -3, -4,
  -4, -3, -3, -3, -3, -2, -2, -1, -1, -1, -1, 0, 0, 1, 1, 1,
  1, 0, 0, -1, -1, -1, -1, -2, -2, -3, -3, -3, -3, -4, -4, -3,
  -3, -3, -3, -4, -4, -5, -5, -5, -5, -6, -6, -7, -7, -7, -7, -6,
  -6, -5, -5, -5, -5, -4, -4, -5, -5, -5, -5, -4, -4, -3, -3, -3,
  -3, -2, -2, -3, -3, -3, -3, -2, -2, -1, -1, -1, -1, -2, -2, -1,
  -1, -1, -1, -2, -2, -1, -1, -1, -1, 0, 0, -1, -1, -1, -1, 0,
  0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 2, 2, 2,
  2, 1, 1, 2, 2, 2, 2, 3, 3, 2, 2, 2, 2, 3, 3, 2,
  2, 2, 2, 3, 3, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 1,
  1, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0,
  0, -1]
private def prefix59 (r : ℕ) : ℤ := (prefix59Data[r]?).getD 0

private def weightData : Array ℕ := #[
  0, 65536, 36179, 25558, 19973, 16496, 14109, 12363, 11026, 9967, 9107, 8392, 7789, 7273, 6825, 6433,
  6087, 5779, 5503, 5253, 5028, 4822, 4633, 4460, 4300, 4152, 4015, 3887, 3768, 3656, 3552, 3453]
private def weight (r : ℕ) : ℕ := (weightData[r]?).getD 0

-- Euler's criterion reduces each character evaluation to an equality of naturals.
private def quadraticValue (q n : ℕ) : ℤ :=
  if n % q = 0 then 0 else if n ^ (q/2) % q = 1 % q then 1 else -1

private lemma character_value (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (n : ℕ) :
    quadraticChar (ZMod q) (n : ZMod q) = quadraticValue q n := by
  have hz : (n : ZMod q) = 0 ↔ n % q = 0 := by
    simpa only [Nat.cast_zero, Nat.zero_mod] using ZMod.natCast_eq_natCast_iff' n 0 q
  have hp : (n : ZMod q) ^ (q/2) = 1 ↔ n ^ (q/2) % q = 1 % q := by
    simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (n ^ (q/2)) 1 q
  unfold quadraticValue
  by_cases h : n % q = 0
  · rw [if_pos h, hz.mpr h, quadraticChar_zero]
  · rw [if_neg h, quadraticChar_eq_pow_of_char_ne_two (by simpa only [ZMod.ringChar_zmod_n] using hq)
        (fun e => h (hz.mp e)), ZMod.card]
    by_cases good : n ^ (q/2) % q = 1 % q
    · rw [if_pos (hp.mpr good), if_pos good]
    · rw [if_neg (fun e => good (hp.mp e)), if_neg good]

private abbrev rowOK (q Q R : ℕ) (A : ℕ → ℤ) (i : ℕ) : Prop :=
  let j := (i + 1) % Q
  (A j = A i + if j.Coprime Q then quadraticValue q j else 0) ∧ (A i).natAbs ≤ R

private lemma all_of_blocks (k w : ℕ) (hw : 0 < w) (P : ℕ → Prop)
    (h : ∀ b : Fin k, ∀ r : Fin w, P (w * b.val + r.val)) :
    ∀ i : Fin (k*w), P i.val := by
  intro i
  have hi : i.val / w < k := (Nat.div_lt_iff_lt_mul hw).2 i.isLt
  simpa only [Nat.div_add_mod] using h ⟨i.val / w, hi⟩ ⟨i.val % w, Nat.mod_lt _ hw⟩

private lemma rows23 : ∀ i : Fin 46, rowOK 23 46 4 prefix23 i.val := by
  apply all_of_blocks 2 23 (by decide) (rowOK 23 46 4 prefix23)
  intro b
  fin_cases b <;> decide +kernel

private lemma rows29 : ∀ i : Fin 58, rowOK 29 58 4 prefix29 i.val := by
  apply all_of_blocks 2 29 (by decide) (rowOK 29 58 4 prefix29)
  intro b
  fin_cases b <;> decide +kernel

private lemma rows59 : ∀ i : Fin 354, rowOK 59 354 7 prefix59 i.val := by
  apply all_of_blocks 6 59 (by decide) (rowOK 59 354 7 prefix59)
  intro b
  fin_cases b <;> decide +kernel

/-- The quadratic characters at three prime conductors are zero-free on a height-one rectangle. -/
private theorem primitive_rectangle (q : ℕ) [NeZero q] [Fact q.Prime] (hq : q = 23 ∨ q = 29 ∨ q = 59)
    (s : ℂ) (ha : 6/7 ≤ s.re) (hb : s.re ≤ 7/8) (hH : |s.im| ≤ 1) :
    DirichletCharacter.LFunction ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)) s ≠ 0 := by
  rcases hq with rfl | rfl | rfl
  · apply rectangle 23 46 16 4 (by decide) (by decide) prefix23 weight
      (by decide +kernel) ?_ (fun i => (rows23 i).2) ?_ ?_ s ha hb hH
    · intro i
      simpa only [character_value 23 (by decide)] using (rows23 i).1
    · unfold GRH.DirichletPrefix.Table
      decide +kernel
    · decide +kernel
  · apply rectangle 29 58 16 4 (by decide) (by decide) prefix29 weight
      (by decide +kernel) ?_ (fun i => (rows29 i).2) ?_ ?_ s ha hb hH
    · intro i
      simpa only [character_value 29 (by decide)] using (rows29 i).1
    · unfold GRH.DirichletPrefix.Table
      decide +kernel
    · decide +kernel
  · apply rectangle 59 354 29 7 (by decide) (by decide) prefix59 weight
      (by decide +kernel) ?_ (fun i => (rows59 i).2) ?_ ?_ s ha hb hH
    · intro i
      simpa only [character_value 59 (by decide)] using (rows59 i).1
    · unfold GRH.DirichletPrefix.Table
      decide +kernel
    · decide +kernel

/-- The extra Euler factors cannot introduce a zero in positive real part. -/
private lemma lifted_nonzero {q Q : ℕ} [NeZero q] [NeZero Q] (hQ : q ∣ Q)
    (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (s : ℂ) (hs : 0 < s.re)
    (hz : χ.LFunction s ≠ 0) : (DirichletCharacter.changeLevel hQ χ).LFunction s ≠ 0 := by
  rw [DirichletCharacter.LFunction_changeLevel hQ χ (s := s) (.inl hn)]
  refine mul_ne_zero hz (Finset.prod_ne_zero_iff.mpr ?_)
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_neg_of_pos hs)
  have small : ‖χ (p : ZMod q) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _))
      (by simpa only [one_mul] using hpow)
  intro eq
  have val : χ (p : ZMod q) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp eq).symm
  simpa only [val, norm_one, lt_self_iff_false] using small

/-- All lifts of three quadratic characters are zero-free on the stated rectangle,
and every closed subrectangle admits the mission's finite Dirichlet grid. -/
theorem solution (q Q : ℕ) [NeZero q] [NeZero Q] [Fact q.Prime]
    (hq : q = 23 ∨ q = 29 ∨ q = 59) (hQ : q ∣ Q) :
    let χ : DirichletCharacter ℂ q := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
    let ψ := DirichletCharacter.changeLevel hQ χ
    (∀ s : ℂ, 6/7 ≤ s.re → s.re ≤ 7/8 → |s.im| ≤ 1 →
      χ.LFunction s ≠ 0 ∧ ψ.LFunction s ≠ 0) ∧
    (∀ a b H : ℝ, 6/7 ≤ a → a ≤ b → b ≤ 7/8 → 0 ≤ H → H ≤ 1 →
      ∃ m : ℕ, GRH.DirichletGrid.Passes ψ a b H m) := by
  let χ : DirichletCharacter ℂ q := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  let ψ := DirichletCharacter.changeLevel hQ χ
  have hq2 : q ≠ 2 := by rcases hq with h | h | h <;> omega
  have hn : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).2
    exact quadraticChar_ne_one (by simpa only [ZMod.ringChar_zmod_n] using hq2)
  have hψ : ψ ≠ 1 := fun h => hn ((DirichletCharacter.changeLevel_eq_one_iff hQ).1 h)
  have nz (s : ℂ) (ha : 6/7 ≤ s.re) (hb : s.re ≤ 7/8) (hH : |s.im| ≤ 1) :
      χ.LFunction s ≠ 0 ∧ ψ.LFunction s ≠ 0 := by
    have base := primitive_rectangle q hq s ha hb hH
    exact ⟨base, lifted_nonzero hQ χ hn s (lt_of_lt_of_le (by norm_num : (0:ℝ) < 6/7) ha) base⟩
  refine ⟨nz, ?_⟩
  intro a b H ha hab hb hH hH1
  apply (GRH.dirichlet_rectangle_nonzero_iff_finite_grid Q ψ hψ a b H
    ((by norm_num : (1/2:ℝ) ≤ 6/7).trans ha) hab (hb.trans (by norm_num)) hH).1
  intro z hz
  exact (nz z (ha.trans hz.1.1) (hz.1.2.trans hb) ((abs_le.mpr hz.2).trans hH1)).2
