-- Prove2me | Definitions.hex_fb.hex_8e.Def_Prove2MeCompactTwoDifferenceDensity
-- name    : Prove2MeCompactTwoDifferenceDensity
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:25:47.622287+00:00
-- url     : https://prove2.me/theorems/fb8e2315-c58b-5ac6-ad73-d52e243ca1df
-- title:
--   Exact two-difference Motzkin density in compact abelian groups — definitions
-- statement:
--   Measurable sets are Borel for the stated measurable structure. Avoidance includes equal pairs of points. The circle norm is distance to the integer class.
-- source:
--   Candela, Chamizo and Córdoba, On sets with missing differences in compact abelian groups, Problem 1.1, two forbidden differences, https://arxiv.org/abs/2408.09301

import Mathlib

namespace Prove2MeCompactTwoDifferenceDensity

def Avoids {G : Type*} [AddCommGroup G] (A : Set G) (a b : G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, y-x ≠ a ∧ y-x ≠ b

noncomputable def motzkin {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) (a b : G) : ℝ :=
  sSup {v : ℝ | ∃ A : Set G, MeasurableSet A ∧ Avoids A a b ∧ v=(μ A).toReal}

noncomputable def characterValue {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (a b : G) : ℝ :=
  sSup {v : ℝ | ∃ χ : G →+ UnitAddCircle, Continuous χ ∧ v=min ‖χ a‖ ‖χ b‖}

end Prove2MeCompactTwoDifferenceDensity


