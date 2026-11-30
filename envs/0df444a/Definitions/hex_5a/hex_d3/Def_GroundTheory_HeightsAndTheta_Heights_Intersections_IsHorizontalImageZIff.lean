-- Prove2me | Definitions.hex_5a.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZIff
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZIff
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:36:25.791004+00:00
-- url     : https://prove2.me/theorems/5ad36654-262c-4ecd-995d-346873b38d29
-- title:
--   Is Horizontal Image ZIff
-- statement:
--   Definitions and structural lemmas for Is Horizontal Image ZIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsHorizontalImageZIff.lean

import Mathlib
import Definitions.hex_3c.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsPrimeSpanXb
import Definitions.hex_22.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalSpanXb
import Definitions.hex_52.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalSpanTwo
import Definitions.hex_0c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IdDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
namespace ArithmeticIntersectionCycle
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
end ArithmeticIntersectionCycle
end GroundTheory.Heights₂.Heights.Inter


