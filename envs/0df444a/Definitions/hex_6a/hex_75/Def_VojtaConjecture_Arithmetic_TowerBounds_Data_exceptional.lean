-- Prove2me | Definitions.hex_6a.hex_75.Def_VojtaConjecture_Arithmetic_TowerBounds_Data_exceptional
-- name    : VojtaConjecture_Arithmetic_TowerBounds_Data_exceptional
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:26.139489+00:00
-- url     : https://prove2.me/theorems/6a75a0a6-badc-5c29-9813-38c2a7a52e8f
-- title:
--   Exceptional set of the data
-- statement:
--   The exceptional set of the data: the union of the supports of the three divisors with points outside the charts, where the first section is not a unit, or where some small-height polynomial in the base coordinates fails to be a unit.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:312

import Mathlib
import Definitions.hex_e7.hex_51.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_support
import Definitions.hex_8d.hex_03.Def_VojtaConjecture_Arithmetic_TowerBounds_Data

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module TopologicalSpace Arithmetic.VojtaInequality.EffectiveForm Arithmetic.CompleteVarieties Variety
section
variable {k : Type} [Field k] [NumberField k] {V : Variety k}
variable {K D A : V.Divisor} {g : ℕ}

def Data.exceptional (Δ : Data K D A g) (e : ℕ) : Set V.X :=
  K.support ∪ D.support ∪ A.support ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ IsUnitAt x (Δ.σ 0)} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧ Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded e H ∧ ¬ IsUnitAt x (MvPolynomial.aeval Δ.atlas.τ H)})


