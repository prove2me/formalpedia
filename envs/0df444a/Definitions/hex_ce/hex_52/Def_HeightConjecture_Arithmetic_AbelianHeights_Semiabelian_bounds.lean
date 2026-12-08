-- Prove2me | Definitions.hex_ce.hex_52.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_bounds
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_bounds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:27.71785+00:00
-- url     : https://prove2.me/theorems/ce52c60a-25ea-5126-932a-87ebcea620a2
-- title:
--   Set of height bounds for a form
-- statement:
--   The set of real numbers $H$ such that, eventually over all finite extensions, the smooth multipliers of the given top form have degree below $H$.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:279

import Mathlib
import Definitions.hex_42.hex_67.Def_Common_Arithmetic_AbelianHeights_Neron_Eventually
import Definitions.hex_30.hex_9a.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_dim
import Definitions.hex_df.hex_fc.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAlgebraFunctionField
import Definitions.hex_d1.hex_61.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_DegreeBelow
import Definitions.hex_6a.hex_e4.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_smoothMultipliers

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

def bounds [NumberField k] (m : TopFormModel k A.functionField A.dim) : Set ℝ := {H |
  Common.Arithmetic.AbelianHeights.Neron.Eventually k A.functionField fun L' K' _ _ _ _ _ => DegreeBelow m (smoothMultipliers L' (𝓞 L') (m.formIn L' K')) H}


