-- Prove2me | Definitions.hex_f5.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichUpper
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichUpper
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:04:20.566137+00:00
-- url     : https://prove2.me/theorems/f53ebef9-c44d-4f20-a069-ed074e8c25a6
-- title:
--   Res Chi Sandwich Upper
-- statement:
--   Definitions and structural lemmas for Res Chi Sandwich Upper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichUpper.lean

import Mathlib
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
import Definitions.hex_b7.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ResChiSandwich
open MvPolynomial MeasureTheory Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
  GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
open scoped ComplexOrder Matrix
noncomputable section
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
end
end ResChiSandwich
end GroundTheory.Heights₂.Heights.HilbertSamuel


