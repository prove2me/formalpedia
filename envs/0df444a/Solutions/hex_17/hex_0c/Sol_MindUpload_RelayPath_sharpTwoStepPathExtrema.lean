-- Prove2me | solution 1 for MindUpload.RelayPath.sharpTwoStepPathExtrema
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:42:36.521953+00:00
-- url     : https://prove2.me/submissions/3640a3b4-0c64-41d1-bc85-fce1c476fd02

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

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
  let f : ℤ → ℤ := fun x => x*(C-x)+(A-x)*(B-C+x)
  let L := max 0 (C-B)
  let U := min A C
  let q := A+2*C-B
  let r := (q+2)/4
  let P := max L (min U r)
  change (0 ≤ L ∧ 0 ≤ C-L ∧ 0 ≤ A-L ∧ 0 ≤ B-C+L) ∧
    (0 ≤ U ∧ 0 ≤ C-U ∧ 0 ≤ A-U ∧ 0 ≤ B-C+U) ∧
    (0 ≤ P ∧ 0 ≤ C-P ∧ 0 ≤ A-P ∧ 0 ≤ B-C+P) ∧
    (∀ x, (0 ≤ x ∧ 0 ≤ C-x ∧ 0 ≤ A-x ∧ 0 ≤ B-C+x) →
      min (f L) (f U) ≤ f x ∧ f x ≤ f P)
  have hLU : L ≤ U := by dsimp [L, U]; omega
  have feas (x : ℤ) :
      (0 ≤ x ∧ 0 ≤ C-x ∧ 0 ≤ A-x ∧ 0 ≤ B-C+x) ↔ L ≤ x ∧ x ≤ U := by
    dsimp [L, U]
    omega
  have hLP : L ≤ P := le_max_left _ _
  have hPU : P ≤ U := by dsimp [P]; omega
  have hround : 4*r-2 ≤ q ∧ q ≤ 4*r+1 := by dsimp [r]; omega
  have inc (x y : ℤ) (hxy : x ≤ y) (hyr : y ≤ r) : f x ≤ f y := by
    by_cases heq : x = y
    · subst y; exact le_rfl
    have hx : x+1 ≤ y := by omega
    have h1 : 0 ≤ y-x := by omega
    have h2 : 0 ≤ q-2*(x+y) := by omega
    have hp := mul_nonneg h1 h2
    dsimp [f, q] at *
    nlinarith
  have dec (x y : ℤ) (hrx : r ≤ x) (hxy : x ≤ y) : f y ≤ f x := by
    by_cases heq : x = y
    · subst y; exact le_rfl
    have hy : x+1 ≤ y := by omega
    have h1 : 0 ≤ y-x := by omega
    have h2 : 0 ≤ 2*(x+y)-q := by omega
    have hp := mul_nonneg h1 h2
    dsimp [f, q] at *
    nlinarith
  refine ⟨(feas L).mpr ⟨le_rfl, hLU⟩, (feas U).mpr ⟨hLU, le_rfl⟩,
    (feas P).mpr ⟨hLP, hPU⟩, ?_⟩
  intro x hx
  obtain ⟨hLx, hxU⟩ := (feas x).mp hx
  constructor
  · by_cases hq : q ≤ 2*(L+U)
    · apply (min_le_right (f L) (f U)).trans
      have h1 : 0 ≤ U-x := by omega
      have h2 : 0 ≤ 2*(x+U)-q := by omega
      have hp := mul_nonneg h1 h2
      dsimp [f, q] at *
      nlinarith
    · apply (min_le_left (f L) (f U)).trans
      have h1 : 0 ≤ x-L := by omega
      have h2 : 0 ≤ q-2*(x+L) := by omega
      have hp := mul_nonneg h1 h2
      dsimp [f, q] at *
      nlinarith
  · by_cases hrL : r ≤ L
    · have hP : P = L := by dsimp [P]; omega
      rw [hP]
      exact dec L x hrL hLx
    · by_cases hUr : U ≤ r
      · have hP : P = U := by dsimp [P]; omega
        rw [hP]
        exact inc x U hxU hUr
      · have hP : P = r := by dsimp [P]; omega
        rw [hP]
        by_cases hxr : x ≤ r
        · exact inc x r hxr le_rfl
        · exact dec r x le_rfl (by omega)
