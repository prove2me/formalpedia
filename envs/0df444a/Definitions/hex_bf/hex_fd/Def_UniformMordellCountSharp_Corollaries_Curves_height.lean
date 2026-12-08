-- Prove2me | Definitions.hex_bf.hex_fd.Def_UniformMordellCountSharp_Corollaries_Curves_height
-- name    : UniformMordellCountSharp_Corollaries_Curves_height
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:15.265708+00:00
-- url     : https://prove2.me/theorems/bffdfdd0-b1c8-52d0-9bf8-2a0657ca470c
-- title:
--   Height of a bivariate polynomial
-- statement:
--   The sum of absolute log heights of all coefficients of a bivariate polynomial over a number field.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:38

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField

def height {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, Common.AbcStatement.absoluteLogHeight ((G.coeff i).coeff j)


