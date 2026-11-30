-- Prove2me | solution 1 for NullConeJT.torsion_free_spin_connection_unique
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:58:03.887849+00:00
-- url     : https://prove2.me/submissions/8934da92-4c38-4b59-89bb-2ddc60c4d938

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open NullConeJT

theorem solution (e0 e1 : OneForm) (p : Point) (nondegenerate : wedge (e0 p) (e1 p) ≠ 0) :
    ∃! ω : ℝ × ℝ,
      exterior e0 p + wedge ω (e1 p) = 0 ∧ exterior e1 p + wedge ω (e0 p) = 0 := by
  let a := e0 p
  let b := e1 p
  let d := wedge a b
  let A := exterior e0 p
  let B := exterior e1 p
  change ∃! ω : ℝ × ℝ, A + wedge ω b = 0 ∧ B + wedge ω a = 0
  let ω : ℝ × ℝ := ((B * b.1 - A * a.1) / d, (B * b.2 - A * a.2) / d)
  have d0 : d ≠ 0 := nondegenerate
  have solve : A + wedge ω b = 0 ∧ B + wedge ω a = 0 := by
    constructor <;> dsimp [ω, wedge] <;> field_simp [d0] <;> dsimp [d, wedge] <;> ring
  refine ⟨ω, solve, ?_⟩
  intro x hx
  have h0 : (x.1 - ω.1) * b.2 - (x.2 - ω.2) * b.1 = 0 := by
    have hx0 : A + (x.1 * b.2 - x.2 * b.1) = 0 := hx.1
    have hs : A + (ω.1 * b.2 - ω.2 * b.1) = 0 := solve.1
    linear_combination hx0 - hs
  have h1 : (x.1 - ω.1) * a.2 - (x.2 - ω.2) * a.1 = 0 := by
    have hx1 : B + (x.1 * a.2 - x.2 * a.1) = 0 := hx.2
    have hs : B + (ω.1 * a.2 - ω.2 * a.1) = 0 := solve.2
    linear_combination hx1 - hs
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x.1 - ω.1) * d = 0 from ?_)).resolve_right d0
    dsimp [d, wedge]
    linear_combination a.1 * h0 - b.1 * h1
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x.2 - ω.2) * d = 0 from ?_)).resolve_right d0
    dsimp [d, wedge]
    linear_combination a.2 * h0 - b.2 * h1
