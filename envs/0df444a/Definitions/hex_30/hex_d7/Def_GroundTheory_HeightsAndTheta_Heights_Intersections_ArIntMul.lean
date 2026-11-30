-- Prove2me | Definitions.hex_30.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArIntMul
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_ArIntMul
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:44:41.538028+00:00
-- url     : https://prove2.me/theorems/30d710af-6644-4b8f-8523-e0c69d7225a3
-- title:
--   Ar Int Mul
-- statement:
--   Definitions and structural lemmas for Ar Int Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ArIntMul.lean

import Mathlib
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end GroundTheory.Heights₂.Heights.Inter


