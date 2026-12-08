-- Prove2me | Definitions.hex_87.hex_ad.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_stableHeight
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_stableHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:45.021263+00:00
-- url     : https://prove2.me/theorems/87ad5da8-3230-5d02-a0fb-1b196d6e3bc4
-- title:
--   Stable height of a top form model
-- statement:
--   The infimum of the set of admissible height bounds for a top form model over a number field.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:282

import Mathlib
import Definitions.hex_ce.hex_52.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Neron Module
variable {k : Type} [Field k]
variable {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety k}

def stableHeight [NumberField k] (m : TopFormModel k A.functionField A.dim) : ℝ := sInf (bounds m)


