-- Prove2me | Definitions.hex_0d.hex_da.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_CanonicalLe
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_CanonicalLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:54:30.669829+00:00
-- url     : https://prove2.me/theorems/0dda9974-c2c8-5f2d-b293-adb0b8530b92
-- title:
--   Canonical forms height bound
-- statement:
--   A predicate bounding by $h$ the sum of log-sizes of values of sections over all places, for sections of canonical powers with unit mass or logarithmic condition.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:436

import Mathlib
import Definitions.hex_9f.hex_8e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsLogarithmic
import Definitions.hex_2c.hex_a9.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsParameter
import Definitions.hex_af.hex_94.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsSection
import Definitions.hex_85.hex_3d.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_mass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
variable {F : Type} [Field F] (C : SmoothCurve F)
variable {C}

def CanonicalLe [NumberField F] (x : C.Point) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)
  (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field) (a' : FinitePlace F → F),
  IsParameter x t → (∀ v, IsSection x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.mass σ m (s v) t ≤ 1) →
  (∀ v, IsSection x T m t (s' v) (a' v) ∧ IsLogarithmic (s' v • Common.Arithmetic.SmoothCurve.power F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h


