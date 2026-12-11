-- Prove2me | solution 1 for Mata2024.Bridges.policySpliceGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:31.3354+00:00
-- url     : https://prove2.me/submissions/8344e239-af52-408a-b7e9-b22c377f90ce

import Theorems.hex_f9.hex_65.Thm_Mata2024_Bridges_regulatorSpliceAtPositiveTime
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (T : ℝ≥0) (hT : 0 < T) (x : ℝ)
    (X Y W L R A B : ℝ≥0→ℝ)
    (hX : ∀ t<T, X t = Y t) (hW : ∀ t, X (T+t) = X T+W t)
    (hL : Monotone L ∧ 0 ≤ L 0 ∧ ∀ t, ContinuousWithinAt L (Ici t) t)
    (hR : Monotone R ∧ 0 ≤ R 0 ∧ ∀ t, ContinuousWithinAt R (Ici t) t)
    (hA : Monotone A ∧ 0 ≤ A 0 ∧ ∀ t, ContinuousWithinAt A (Ici t) t)
    (hB : Monotone B ∧ 0 ≤ B 0 ∧ ∀ t, ContinuousWithinAt B (Ici t) t)
    (hReserve : ∀ t, 0 ≤ x+Y t-L t+R t) :
    let l := leftLim (fun a : ℝ => L a.toNNReal) (T:ℝ)
    let r := leftLim (fun a : ℝ => R a.toNNReal) (T:ℝ)
    let y := x+X T-l+r
    let l' (t : ℝ≥0) := if t<T then L t else l+A (t-T)
    let r' (t : ℝ≥0) := if t<T then R t else r+B (t-T)
    (∀ t, 0 ≤ y+W t-A t+B t) →
    (Monotone l' ∧ 0 ≤ l' 0 ∧ ∀ t, ContinuousWithinAt l' (Ici t) t) ∧
    (Monotone r' ∧ 0 ≤ r' 0 ∧ ∀ t, ContinuousWithinAt r' (Ici t) t) ∧
    (∀ t, 0 ≤ x+X t-l' t+r' t) ∧
    (∀ t, l' (T+t)-leftLim (fun a : ℝ => l' a.toNNReal) (T:ℝ) = A t ∧
          r' (T+t)-leftLim (fun a : ℝ => r' a.toNNReal) (T:ℝ) = B t) := by
  dsimp only
  intro hFurther
  let l := leftLim (fun a : ℝ => L a.toNNReal) (T:ℝ)
  let r := leftLim (fun a : ℝ => R a.toNNReal) (T:ℝ)
  let l' (t : ℝ≥0) := if t<T then L t else l+A (t-T)
  let r' (t : ℝ≥0) := if t<T then R t else r+B (t-T)
  have hl := Mata2024.Bridges.regulatorSpliceAtPositiveTime T hT L A hL.1 hL.2.1 hL.2.2 hA.1 hA.2.1 hA.2.2
  have hr := Mata2024.Bridges.regulatorSpliceAtPositiveTime T hT R B hR.1 hR.2.1 hR.2.2 hB.1 hB.2.1 hB.2.2
  refine ⟨⟨hl.1,hl.2.1,hl.2.2.1⟩,⟨hr.1,hr.2.1,hr.2.2.1⟩,?_,?_⟩
  · intro t
    change 0 ≤ x+X t-l' t+r' t
    by_cases h : t<T
    · simpa only [l',r',if_pos h,hX t h] using hReserve t
    · have he : T+(t-T) = t := add_tsub_cancel_of_le (le_of_not_gt h)
      have hh := hW (t-T)
      rw [he] at hh
      simp only [l',r',if_neg h,hh]
      specialize hFurther (t-T)
      linarith
  · intro t
    change l' (T+t)-leftLim (fun a : ℝ => l' a.toNNReal) (T:ℝ) = A t ∧
      r' (T+t)-leftLim (fun a : ℝ => r' a.toNNReal) (T:ℝ) = B t
    have eL : leftLim (fun a : ℝ => l' a.toNNReal) (T:ℝ) = l := hl.2.2.2.1
    have eR : leftLim (fun a : ℝ => r' a.toNNReal) (T:ℝ) = r := hr.2.2.2.1
    rw [eL,eR]
    exact ⟨hl.2.2.2.2 t, hr.2.2.2.2 t⟩
