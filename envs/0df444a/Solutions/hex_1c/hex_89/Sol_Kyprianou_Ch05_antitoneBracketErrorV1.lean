-- Prove2me | solution 1 for Kyprianou.Ch05.antitoneBracketErrorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:39:23.343565+00:00
-- url     : https://prove2.me/submissions/55f46a09-f325-4251-8af0-28d7131c5075

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Control the interior approximation error by two endpoint errors. -/
theorem solution (f g : Real → Real) (a x b e : Real) (ha : a ≤ x) (hb : x ≤ b)
    (hf : AntitoneOn f (Icc a b))
    (hga : |g a-g x| < e) (hgb : |g b-g x| < e)
    (hfa : |f a-g a| < e) (hfb : |f b-g b| < e) :
    |f x-g x| < 2*e := by
  have h1 := hf (show a ∈ Icc a b from ⟨le_rfl,ha.trans hb⟩)
    (show x ∈ Icc a b from ⟨ha,hb⟩) ha
  have h2 := hf (show x ∈ Icc a b from ⟨ha,hb⟩)
    (show b ∈ Icc a b from ⟨ha.trans hb,le_rfl⟩) hb
  rw [abs_lt] at hga hgb hfa hfb ⊢
  constructor <;> linarith
