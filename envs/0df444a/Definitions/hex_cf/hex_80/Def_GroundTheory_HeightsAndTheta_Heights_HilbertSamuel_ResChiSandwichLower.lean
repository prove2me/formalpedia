-- Prove2me | Definitions.hex_cf.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichLower
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichLower
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:14:25.657486+00:00
-- url     : https://prove2.me/theorems/cf800519-7cc0-4825-8903-717fd308dd34
-- title:
--   Res Chi Sandwich Lower
-- statement:
--   Definitions and structural lemmas for Res Chi Sandwich Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichLower.lean

import Mathlib
import Definitions.hex_f5.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichUpper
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
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
end
end ResChiSandwich
end GroundTheory.Heights₂.Heights.HilbertSamuel


