-- Prove2me | Definitions.hex_f3.hex_d5.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsPointedCurve
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_IsPointedCurve
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:11.965582+00:00
-- url     : https://prove2.me/theorems/f3d5ab02-f771-595e-93e1-6bdb3b70fc1e
-- title:
--   Pointed curve as an algebra of Laurent series
-- statement:
--   A predicate on a subalgebra of Laurent series that it is smooth, all its elements have pole order at least as negative as zero order condition, and its gap set has exactly $g$ elements.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:44

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E]

def IsPointedCurve (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  Algebra.Smooth F A ∧ (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g


