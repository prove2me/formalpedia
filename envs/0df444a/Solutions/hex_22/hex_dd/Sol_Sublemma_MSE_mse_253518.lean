-- Prove2me | solution 1 for Sublemma.MSE.mse_253518
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:58.653213+00:00
-- url     : https://prove2.me/submissions/314dbd1e-9860-4a95-8a92-2c3eaef42661

import Mathlib
import Definitions.hex_1a.hex_01.Def_Sublemma_Rem_mse_253518

set_option autoImplicit false

open Problem

open Problem

private def quadrant (i : Fin 4) (p : Point) : Prop :=
  ![0 ≤ p.1 ∧ 0 ≤ p.2, p.1 ≤ 0 ∧ 0 ≤ p.2,
    p.1 ≤ 0 ∧ p.2 ≤ 0, 0 ≤ p.1 ∧ p.2 ≤ 0] i

private theorem placement (i : Fin 4) (p : Point) :
    p ∈ rotate i '' lower ↔ p ∈ diamond ∧ quadrant i p := by
  rcases p with ⟨x,y⟩
  fin_cases i
  · constructor
    · rintro ⟨⟨a,b⟩, ha,he⟩
      rw [← he]
      obtain ⟨ha,hb,h⟩ := ha
      simp [diamond, quadrant, rotate, abs_of_nonneg ha, abs_of_nonneg hb, ha, hb,
        h, add_comm]
    · rintro ⟨hd,hq⟩
      change |x|+|y| ≤ 1 at hd
      change 0 ≤ x ∧ 0 ≤ y at hq
      obtain ⟨hx,hy⟩ := hq
      rw [abs_of_nonneg hx, abs_of_nonneg hy] at hd
      refine ⟨(x,y), ?_, ?_⟩
      · change 0 ≤ (x) ∧ 0 ≤ (y) ∧ (x)+(y) ≤ 1
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp [rotate]
  · constructor
    · rintro ⟨⟨a,b⟩, ha,he⟩
      rw [← he]
      obtain ⟨ha,hb,h⟩ := ha
      simp [diamond, quadrant, rotate, abs_of_nonneg ha, abs_of_nonneg hb, ha, hb,
        h, add_comm]
    · rintro ⟨hd,hq⟩
      change |x|+|y| ≤ 1 at hd
      change x ≤ 0 ∧ 0 ≤ y at hq
      obtain ⟨hx,hy⟩ := hq
      rw [abs_of_nonpos hx, abs_of_nonneg hy] at hd
      refine ⟨(y,-x), ?_, ?_⟩
      · change 0 ≤ (y) ∧ 0 ≤ (-x) ∧ (y)+(-x) ≤ 1
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp [rotate]
  · constructor
    · rintro ⟨⟨a,b⟩, ha,he⟩
      rw [← he]
      obtain ⟨ha,hb,h⟩ := ha
      simp [diamond, quadrant, rotate, abs_of_nonneg ha, abs_of_nonneg hb, ha, hb,
        h, add_comm]
    · rintro ⟨hd,hq⟩
      change |x|+|y| ≤ 1 at hd
      change x ≤ 0 ∧ y ≤ 0 at hq
      obtain ⟨hx,hy⟩ := hq
      rw [abs_of_nonpos hx, abs_of_nonpos hy] at hd
      refine ⟨(-x,-y), ?_, ?_⟩
      · change 0 ≤ (-x) ∧ 0 ≤ (-y) ∧ (-x)+(-y) ≤ 1
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp [rotate]
  · constructor
    · rintro ⟨⟨a,b⟩, ha,he⟩
      rw [← he]
      obtain ⟨ha,hb,h⟩ := ha
      simp [diamond, quadrant, rotate, abs_of_nonneg ha, abs_of_nonneg hb, ha, hb,
        h, add_comm]
    · rintro ⟨hd,hq⟩
      change |x|+|y| ≤ 1 at hd
      change 0 ≤ x ∧ y ≤ 0 at hq
      obtain ⟨hx,hy⟩ := hq
      rw [abs_of_nonneg hx, abs_of_nonpos hy] at hd
      refine ⟨(-y,x), ?_, ?_⟩
      · change 0 ≤ (-y) ∧ 0 ≤ (x) ∧ (-y)+(x) ≤ 1
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp [rotate]

theorem solution :
    lower ∪ upper = square ∧ upper = halfTurn '' lower ∧
    (∀ p : Point, p ∈ diamond ↔ ∃ i : Fin 4, p ∈ rotate i '' lower) ∧
    (∀ (p : Point) (i j : Fin 4), p.1 ≠ 0 → p.2 ≠ 0 →
      p ∈ rotate i '' lower → p ∈ rotate j '' lower → i = j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    rcases p with ⟨x,y⟩
    change (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1) ∨ (x ≤ 1 ∧ y ≤ 1 ∧ 1 ≤ x+y) ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1
    constructor
    · rintro (⟨hx,hy,h⟩ | ⟨hx,hy,h⟩)
      all_goals exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hx,hx',hy,hy'⟩
      by_cases h : x+y ≤ 1
      · exact Or.inl ⟨hx,hy,h⟩
      · exact Or.inr ⟨hx',hy',by linarith⟩
  · ext p
    rcases p with ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy,h⟩
      refine ⟨(1-x,1-y), ?_, ?_⟩
      · change 0 ≤ 1-x ∧ 0 ≤ 1-y ∧ (1-x)+(1-y) ≤ 1
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp [halfTurn]
    · rintro ⟨⟨a,b⟩,ha,he⟩
      rw [← he]
      obtain ⟨ha,hb,h⟩ := ha
      change 1-a ≤ 1 ∧ 1-b ≤ 1 ∧ 1 ≤ (1-a)+(1-b)
      exact ⟨by linarith, by linarith, by linarith⟩
  · intro p
    constructor
    · intro h
      rcases le_total 0 p.1 with hx | hx <;> rcases le_total 0 p.2 with hy | hy
      · exact ⟨0,(placement 0 p).2 ⟨h,hx,hy⟩⟩
      · exact ⟨3,(placement 3 p).2 ⟨h,hx,hy⟩⟩
      · exact ⟨1,(placement 1 p).2 ⟨h,hx,hy⟩⟩
      · exact ⟨2,(placement 2 p).2 ⟨h,hx,hy⟩⟩
    · rintro ⟨i,hi⟩
      exact ((placement i p).1 hi).1
  · intro p i j hx hy hi hj
    have h1 := ((placement i p).1 hi).2
    have h2 := ((placement j p).1 hj).2
    fin_cases i <;> fin_cases j <;> simp [quadrant] at h1 h2 ⊢ <;>
      first | exact hx (le_antisymm (by tauto) (by tauto)) |
        exact hy (le_antisymm (by tauto) (by tauto))
