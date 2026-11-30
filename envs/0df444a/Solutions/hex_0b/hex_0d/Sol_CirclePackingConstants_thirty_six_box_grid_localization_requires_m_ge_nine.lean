-- Prove2me | solution 1 for CirclePackingConstants.thirty_six_box_grid_localization_requires_m_ge_nine
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:14:37.290419+00:00
-- url     : https://prove2.me/submissions/4b8ccbb1-27cf-4c60-9d70-ab60640fde80

import Mathlib
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace CoarseGridCertificateProof

private def coarseLabels (m : ℕ) (i : Fin 36) :
    Fin (60 * m + 1) × Fin (60 * m + 1) := by
  let a := i.val % 6
  let b := i.val / 6
  have ha : a ≤ 5 := by dsimp [a]; omega
  have hb : b ≤ 5 := by have hi := i.isLt; dsimp [b]; omega
  refine (⟨if a = 5 then 60 * m else (12 * m - 1) * a, ?_⟩, ⟨12 * m * b, ?_⟩)
  · split
    · omega
    · have h := Nat.mul_le_mul (Nat.sub_le (12 * m) 1) ha
      omega
  · have h := Nat.mul_le_mul_left (12 * m) hb
    omega

private theorem coarseLabels_refute (m : Fin 5) (hm : m ≠ 0) :
    (∃ i, (coarseLabels m.val i).1.val = 0) ∧
    (∃ i, (coarseLabels m.val i).2.val = 0) ∧
    (∃ i, (coarseLabels m.val i).1.val = 60 * m.val) ∧
    (∀ i j, i ≠ j →
      (12 * (m.val : ℤ)) ^ 2 <
        (|(coarseLabels m.val i).1.val - ((coarseLabels m.val j).1.val : ℤ)| + 1) ^ 2 +
        (|(coarseLabels m.val i).2.val - ((coarseLabels m.val j).2.val : ℤ)| + 1) ^ 2) ∧
    (∀ i, (m.val : ℤ) ≤ |(coarseLabels m.val i).1.val - 48 * (m.val : ℤ)|) := by
  fin_cases m
  · exact (hm rfl).elim
  all_goals decide +kernel

/-- The localization condition fails at each of the four coarsest positive resolutions. -/
theorem thirty_six_box_grid_localization_fails_for_m_le_four
    (m : ℕ) (hm : 0 < m) (hsmall : m ≤ 4) :
    ¬ (∀ q : Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1),
        (∃ i, (q i).1.val = 0) →
        (∃ i, (q i).2.val = 0) →
        ((∃ i, (q i).1.val = 60 * m) ∨ (∃ i, (q i).2.val = 60 * m)) →
        (∀ i j, i ≠ j →
          (12 * (m : ℤ)) ^ 2 <
            (|(q i).1.val - ((q j).1.val : ℤ)| + 1) ^ 2 +
            (|(q i).2.val - ((q j).2.val : ℤ)| + 1) ^ 2) →
        ∃ f : Fin 6 × Fin 6 ↪ Fin 36, ∀ a b : Fin 6,
          |(q (f (a, b))).1.val - 12 * (m : ℤ) * a.val| < (m : ℤ) ∧
          |(q (f (a, b))).2.val - 12 * (m : ℤ) * b.val| < (m : ℤ)) := by
  intro h
  let k : Fin 5 := ⟨m, by omega⟩
  have hk : k ≠ 0 := by
    intro hzero
    have hval : m = 0 := congrArg Fin.val hzero
    omega
  obtain ⟨hleft, hbottom, hright, hsep, hmiss⟩ := coarseLabels_refute k hk
  obtain ⟨f, hf⟩ := h (coarseLabels m) hleft hbottom (.inl hright) hsep
  have hmatch := (hf 4 0).1
  have hmul : 12 * (m : ℤ) * ((4 : Fin 6).val : ℤ) = 48 * (m : ℤ) := by
    change 12 * (m : ℤ) * 4 = 48 * (m : ℤ)
    omega
  rw [hmul] at hmatch
  exact (not_lt_of_ge (hmiss (f (4, 0)))) hmatch

private def meshFiveLabels (i : Fin 36) : Fin 301 × Fin 301 := by
  let a := i.val % 6
  let b := i.val / 6
  have ha : a ≤ 5 := by dsimp [a]; omega
  have hb : b ≤ 5 := by have hi := i.isLt; dsimp [b]; omega
  refine (⟨if b = 1 then 59 * a + 5 else 60 * a, ?_⟩, ⟨60 * b, by omega⟩)
  split <;> omega

/-- Shifting the second row gives a counterexample to the certificate at resolution five. -/
theorem thirty_six_box_grid_localization_fails_at_five :
    ¬ (∀ q : Fin 36 → Fin 301 × Fin 301,
        (∃ i, (q i).1.val = 0) →
        (∃ i, (q i).2.val = 0) →
        ((∃ i, (q i).1.val = 300) ∨ (∃ i, (q i).2.val = 300)) →
        (∀ i j, i ≠ j →
          (60 : ℤ) ^ 2 <
            (|(q i).1.val - ((q j).1.val : ℤ)| + 1) ^ 2 +
            (|(q i).2.val - ((q j).2.val : ℤ)| + 1) ^ 2) →
        ∃ f : Fin 6 × Fin 6 ↪ Fin 36, ∀ a b : Fin 6,
          |(q (f (a, b))).1.val - 60 * (a.val : ℤ)| < 5 ∧
          |(q (f (a, b))).2.val - 60 * (b.val : ℤ)| < 5) := by
  intro h
  have hsep : ∀ i j, i ≠ j →
      (60 : ℤ) ^ 2 <
        (|(meshFiveLabels i).1.val - ((meshFiveLabels j).1.val : ℤ)| + 1) ^ 2 +
        (|(meshFiveLabels i).2.val - ((meshFiveLabels j).2.val : ℤ)| + 1) ^ 2 := by
    decide +kernel
  have hmissing : ∀ i, ¬ ((meshFiveLabels i).1.val < 5 ∧
      |((meshFiveLabels i).2.val : ℤ) - 60| < 5) := by decide +kernel
  obtain ⟨f, hf⟩ := h meshFiveLabels ⟨0, rfl⟩ ⟨0, rfl⟩ (.inl ⟨5, rfl⟩) hsep
  have hmatch := hf 0 1
  have hx : (meshFiveLabels (f (0, 1))).1.val < 5 := by
    have habs : |((meshFiveLabels (f (0, 1))).1.val : ℤ)| < 5 := by
      simpa using hmatch.1
    have hle := le_abs_self ((meshFiveLabels (f (0, 1))).1.val : ℤ)
    omega
  exact hmissing (f (0, 1)) ⟨hx, by simpa using hmatch.2⟩


private def meshSixLabels : Fin 36 → Fin 361 × Fin 361 :=
  ![(1, 0), (265, 0), (338, 0), (194, 5), (72, 2), (239, 66),
    (360, 68), (134, 44), (0, 72), (299, 104), (71, 76), (177, 100),
    (360, 141), (1, 144), (114, 134), (237, 138), (62, 182), (175, 172),
    (298, 176), (235, 211), (124, 221), (0, 217), (360, 213), (185, 262),
    (61, 253), (297, 247), (0, 289), (120, 292), (360, 285), (249, 299),
    (72, 347), (213, 360), (1, 360), (142, 360), (286, 360), (357, 360)]

/-- An exact separated configuration misses the grid vertex at (72,144) at mesh six. -/
theorem thirty_six_box_grid_localization_fails_at_six :
    ¬ (∀ q : Fin 36 → Fin 361 × Fin 361,
        (∃ i, (q i).1.val = 0) →
        (∃ i, (q i).2.val = 0) →
        ((∃ i, (q i).1.val = 360) ∨ (∃ i, (q i).2.val = 360)) →
        (∀ i j, i ≠ j →
          (72 : ℤ) ^ 2 <
            (|(q i).1.val - ((q j).1.val : ℤ)| + 1) ^ 2 +
            (|(q i).2.val - ((q j).2.val : ℤ)| + 1) ^ 2) →
        ∃ f : Fin 6 × Fin 6 ↪ Fin 36, ∀ a b : Fin 6,
          |(q (f (a, b))).1.val - 72 * (a.val : ℤ)| < 6 ∧
          |(q (f (a, b))).2.val - 72 * (b.val : ℤ)| < 6) := by
  intro h
  have hsep : ∀ i j, i ≠ j →
      (72 : ℤ) ^ 2 <
        (|(meshSixLabels i).1.val - ((meshSixLabels j).1.val : ℤ)| + 1) ^ 2 +
        (|(meshSixLabels i).2.val - ((meshSixLabels j).2.val : ℤ)| + 1) ^ 2 := by
    decide +kernel
  have hmissing : ∀ i, ¬ (|((meshSixLabels i).1.val : ℤ) - 72| < 6 ∧
      |((meshSixLabels i).2.val : ℤ) - 144| < 6) := by decide +kernel
  obtain ⟨f, hf⟩ := h meshSixLabels ⟨8, rfl⟩ ⟨0, rfl⟩ (.inl ⟨6, rfl⟩) hsep
  exact hmissing (f (1, 2)) (by simpa using hf 1 2)


/-- The fixed-resolution implication whose existential closure is the open certificate. -/
def BoxGridLocalizesAt (m : ℕ) : Prop :=
  ∀ q : Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1),
    (∃ i, (q i).1.val = 0) →
    (∃ i, (q i).2.val = 0) →
    ((∃ i, (q i).1.val = 60 * m) ∨ (∃ i, (q i).2.val = 60 * m)) →
    (∀ i j, i ≠ j →
      (12 * (m : ℤ)) ^ 2 <
        (|(q i).1.val - ((q j).1.val : ℤ)| + 1) ^ 2 +
        (|(q i).2.val - ((q j).2.val : ℤ)| + 1) ^ 2) →
    ∃ f : Fin 6 × Fin 6 ↪ Fin 36, ∀ a b : Fin 6,
      |(q (f (a, b))).1.val - 12 * (m : ℤ) * a.val| < (m : ℤ) ∧
      |(q (f (a, b))).2.val - 12 * (m : ℤ) * b.val| < (m : ℤ)

private theorem missing_vertex_refutes
    (m : ℕ) (q : Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1)) (a b : Fin 6)
    (hleft : ∃ i, (q i).1.val = 0)
    (hbottom : ∃ i, (q i).2.val = 0)
    (hwall : (∃ i, (q i).1.val = 60 * m) ∨ (∃ i, (q i).2.val = 60 * m))
    (hsep : ∀ i j, i ≠ j →
      (12 * (m : ℤ)) ^ 2 <
        (|(q i).1.val - ((q j).1.val : ℤ)| + 1) ^ 2 +
        (|(q i).2.val - ((q j).2.val : ℤ)| + 1) ^ 2)
    (hmiss : ∀ i, ¬ (|(q i).1.val - 12 * (m : ℤ) * a.val| < (m : ℤ) ∧
      |(q i).2.val - 12 * (m : ℤ) * b.val| < (m : ℤ))) :
    ¬ BoxGridLocalizesAt m := by
  intro h
  obtain ⟨f, hf⟩ := h q hleft hbottom hwall hsep
  exact hmiss (f (a, b)) (hf a b)

private def meshLabels7 : Fin 36 → Fin 421 × Fin 421 :=
  ![(1, 1), (314, 1), (397, 0), (230, 6), (84, 0), (279, 76),
    (420, 80), (156, 43), (0, 84), (349, 123), (83, 83), (205, 113),
    (420, 167), (4, 167), (131, 151), (275, 160), (74, 211), (201, 197),
    (346, 206), (273, 245), (146, 259), (0, 251), (420, 250), (214, 307),
    (71, 294), (347, 289), (0, 337), (139, 342), (416, 335), (287, 346),
    (84, 414), (250, 420), (1, 420), (167, 420), (334, 415), (418, 418)]

theorem thirty_six_box_grid_localization_fails_at_7 : ¬ BoxGridLocalizesAt 7 := by
  exact missing_vertex_refutes 7 meshLabels7 1 2
    ⟨8, rfl⟩ ⟨2, rfl⟩ (.inl ⟨6, rfl⟩) (by decide +kernel) (by decide +kernel)

private def meshLabels8 : Fin 36 → Fin 481 × Fin 481 :=
  ![(2, 0), (357, 0), (453, 0), (262, 3), (97, 0), (319, 87),
    (480, 91), (179, 49), (0, 96), (399, 140), (95, 95), (233, 128),
    (480, 189), (2, 192), (149, 173), (314, 182), (83, 241), (229, 224),
    (395, 235), (311, 282), (167, 296), (0, 287), (480, 284), (244, 351),
    (81, 336), (397, 330), (0, 385), (158, 391), (479, 385), (328, 395),
    (93, 460), (286, 480), (0, 480), (191, 480), (382, 479), (479, 480)]

theorem thirty_six_box_grid_localization_fails_at_8 : ¬ BoxGridLocalizesAt 8 := by
  exact missing_vertex_refutes 8 meshLabels8 1 2
    ⟨8, rfl⟩ ⟨0, rfl⟩ (.inl ⟨6, rfl⟩) (by decide +kernel) (by decide +kernel)

/-- Any resolution that can witness the open certificate is at least nine. -/
theorem thirty_six_box_grid_localization_requires_m_ge_nine
    (m : ℕ) (hpos : 0 < m) (h : BoxGridLocalizesAt m) : 9 ≤ m := by
  by_contra! hsmall
  by_cases hfour : m ≤ 4
  · exact thirty_six_box_grid_localization_fails_for_m_le_four m hpos hfour h
  have hm : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hm with rfl | rfl | rfl | rfl
  · exact thirty_six_box_grid_localization_fails_at_five h
  · exact thirty_six_box_grid_localization_fails_at_six h
  · exact thirty_six_box_grid_localization_fails_at_7 h
  · exact thirty_six_box_grid_localization_fails_at_8 h

end CoarseGridCertificateProof


theorem solution (m : ℕ) (hm : 0 < m) (hcert : ∀ q : Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1),
    (∃ i, (q i).1.val = 0) →
    (∃ i, (q i).2.val = 0) →
    ((∃ i, (q i).1.val = 60 * m) ∨ (∃ i, (q i).2.val = 60 * m)) →
    (∀ i j, i ≠ j →
      (12 * (m : ℤ)) ^ 2 <
        (|(q i).1.val - ((q j).1.val : ℤ)| + 1) ^ 2 +
        (|(q i).2.val - ((q j).2.val : ℤ)| + 1) ^ 2) →
    ∃ f : Fin 6 × Fin 6 ↪ Fin 36, ∀ a b : Fin 6,
      |(q (f (a, b))).1.val - 12 * (m : ℤ) * a.val| < (m : ℤ) ∧
      |(q (f (a, b))).2.val - 12 * (m : ℤ) * b.val| < (m : ℤ)) : 9 ≤ m :=
  CoarseGridCertificateProof.thirty_six_box_grid_localization_requires_m_ge_nine m hm hcert
