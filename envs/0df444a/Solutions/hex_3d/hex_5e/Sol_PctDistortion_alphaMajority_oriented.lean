-- Prove2me | solution 1 for PctDistortion.alphaMajority_oriented
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:10:31.969635+00:00
-- url     : https://prove2.me/submissions/1d48ba5c-a966-47d6-8b45-76df210fe2cc

import Definitions.hex_12.hex_27.Def_PctDistortion_Election
import Definitions.hex_6c.hex_13.Def_PctDistortion_alphaMajority
import Definitions.hex_b3.hex_c5.Def_PctDistortion_inDeg
set_option autoImplicit false
open PctDistortion

theorem solution (α : ℝ) (hα : 1 / 2 ≤ α) {V C : Type} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (E : Election V C) : IsOriented (alphaMajority α E) := by
  classical
  intro i j hij hji
  let A : Finset V := Finset.univ.filter (fun v => E.prefers v i j)
  let B : Finset V := Finset.univ.filter (fun v => E.prefers v j i)
  change ⌊α * (Fintype.card V : ℝ) + 1⌋₊ ≤ A.card at hij
  change ⌊α * (Fintype.card V : ℝ) + 1⌋₊ ≤ B.card at hji
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvA hvB
    have h₁ : E.prefers v i j := (Finset.mem_filter.mp hvA).2
    have h₂ : E.prefers v j i := (Finset.mem_filter.mp hvB).2
    letI : IsStrictTotalOrder C (E.prefers v) := E.isStrictTotalOrder v
    exact asymm h₁ h₂
  have hcards : A.card + B.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_univ (A ∪ B)
  have hα0 : 0 ≤ α := by linarith
  have hfloor : α * (Fintype.card V : ℝ) <
      (⌊α * (Fintype.card V : ℝ) + 1⌋₊ : ℝ) := by
    rw [Nat.floor_add_one (mul_nonneg hα0 (Nat.cast_nonneg _)), Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hA : α * (Fintype.card V : ℝ) < (A.card : ℝ) :=
    hfloor.trans_le (by exact_mod_cast hij)
  have hB : α * (Fintype.card V : ℝ) < (B.card : ℝ) :=
    hfloor.trans_le (by exact_mod_cast hji)
  have hsum : (A.card : ℝ) + (B.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hcards
  have hhalf := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (Fintype.card V) :
    (0 : ℝ) ≤ (Fintype.card V : ℝ))
  nlinarith
