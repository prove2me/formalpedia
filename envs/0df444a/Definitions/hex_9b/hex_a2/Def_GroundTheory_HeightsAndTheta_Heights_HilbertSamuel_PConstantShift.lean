-- Prove2me | Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:11:14.683275+00:00
-- url     : https://prove2.me/theorems/9ba21718-2893-5ec1-898b-2b039b5ccdbf
-- title:
--   PConstant Shift
-- statement:
--   Definitions and structural lemmas for PConstant Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConstantShift.lean

import Mathlib
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology MeasureTheory
noncomputable section
namespace ConstantShift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end ConstantShift
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


