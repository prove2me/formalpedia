-- Prove2me | solution 2 for MindUpload.RelayPath.sharpTwoStepPathExtrema
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:43:35.560294+00:00
-- url     : https://prove2.me/submissions/7cc2a6cd-aa61-4eb4-98d2-4025adc37981

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem solution (A B C : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hT : C ≤ A+B) :
    let feasible := fun x : ℤ => 0 ≤ x ∧ 0 ≤ C-x ∧ 0 ≤ A-x ∧ 0 ≤ B-C+x
    let paths := fun x : ℤ => x*(C-x)+(A-x)*(B-C+x)
    let lo := max 0 (C-B)
    let hi := min A C
    let peak := max lo (min hi ((A+2*C-B+2)/4))
    feasible lo ∧ feasible hi ∧ feasible peak ∧
    (∀ x, feasible x → min (paths lo) (paths hi) ≤ paths x ∧ paths x ≤ paths peak) := by
  let feasible := fun x : ℤ => 0 ≤ x ∧ 0 ≤ C-x ∧ 0 ≤ A-x ∧ 0 ≤ B-C+x
  let paths := fun x : ℤ => x*(C-x)+(A-x)*(B-C+x)
  let lo : ℤ := max 0 (C-B)
  let hi : ℤ := min A C
  let q : ℤ := (A+2*C-B+2)/4
  let peak : ℤ := max lo (min hi q)
  change feasible lo ∧ feasible hi ∧ feasible peak ∧
    (∀ x, feasible x → min (paths lo) (paths hi) ≤ paths x ∧ paths x ≤ paths peak)
  have feasible_iff (x : ℤ) : feasible x ↔ lo ≤ x ∧ x ≤ hi := by
    dsimp [feasible, lo, hi]
    omega
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    omega
  have hpeak : lo ≤ peak ∧ peak ≤ hi := by
    dsimp [peak]
    omega
  have hq₁ : 4*q ≤ A+2*C-B+2 := by
    dsimp [q]
    omega
  have hq₂ : A+2*C-B+2 < 4*q+4 := by
    dsimp [q]
    omega
  refine ⟨(feasible_iff lo).2 ⟨le_refl _, hlohi⟩,
    (feasible_iff hi).2 ⟨hlohi, le_refl _⟩,
    (feasible_iff peak).2 hpeak, ?_⟩
  intro x hx
  obtain ⟨hxl, hxh⟩ := (feasible_iff x).1 hx
  constructor
  · by_cases hdir : 2*(lo+hi) ≤ A+2*C-B
    · have hprod := mul_nonneg (show 0 ≤ x-lo by omega)
        (show 0 ≤ A+2*C-B-2*(x+lo) by omega)
      have hbound : paths lo ≤ paths x := by
        dsimp [paths]
        nlinarith [hprod]
      exact (min_le_left _ _).trans hbound
    · have hprod := mul_nonneg (show 0 ≤ hi-x by omega)
        (show 0 ≤ 2*(hi+x)-(A+2*C-B) by omega)
      have hbound : paths hi ≤ paths x := by
        dsimp [paths]
        nlinarith [hprod]
      exact (min_le_right _ _).trans hbound
  · rcases lt_trichotomy x peak with hxp | hxp | hpx
    · have hpq : peak ≤ q := by
        dsimp only [peak] at hxp ⊢
        omega
      have hprod := mul_nonneg (show 0 ≤ peak-x by omega)
        (show 0 ≤ A+2*C-B-2*(x+peak) by omega)
      dsimp [paths]
      nlinarith [hprod]
    · exact le_of_eq (congrArg paths hxp)
    · have hqp : q ≤ peak := by
        dsimp only [peak] at hpx ⊢
        omega
      have hprod := mul_nonneg (show 0 ≤ x-peak by omega)
        (show 0 ≤ 2*(x+peak)-(A+2*C-B) by omega)
      dsimp [paths]
      nlinarith [hprod]
