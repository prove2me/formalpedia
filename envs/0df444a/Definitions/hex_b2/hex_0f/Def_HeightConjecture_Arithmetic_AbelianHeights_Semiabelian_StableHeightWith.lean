-- Prove2me | Definitions.hex_b2.hex_0f.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_StableHeightWith
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_StableHeightWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:31.374138+00:00
-- url     : https://prove2.me/theorems/b20f5b29-a32d-5fa7-9e43-03e0c11960b8
-- title:
--   Stable height bound with a bound function
-- statement:
--   A predicate on a bound function $C$. For every suitable abelian variety and regular model, the stable height is the greatest lower bound of the admissible heights and lies below the given height bound.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:291

import Mathlib
import Definitions.hex_26.hex_b4.Def_HeightConjecture_Arithmetic_AbelianHeights_Dual_ForAllVarieties
import Definitions.hex_87.hex_ad.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_stableHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Neron Arithmetic.AbelianHeights.Dual Module
variable {k : Type} [Field k]
variable {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety k}

def StableHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ForAllVarieties C fun _ _ _ _ m H => IsGLB (bounds m) (stableHeight m) ∧ stableHeight m ≤ H


