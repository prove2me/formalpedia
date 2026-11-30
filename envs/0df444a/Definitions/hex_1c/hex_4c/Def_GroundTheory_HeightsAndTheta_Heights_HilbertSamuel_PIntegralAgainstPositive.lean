-- Prove2me | Definitions.hex_1c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:06:37.920708+00:00
-- url     : https://prove2.me/theorems/1c4cda10-9b9a-5971-895c-8b915ff8bd50
-- title:
--   PIntegral Against Positive
-- statement:
--   Definitions and structural lemmas for PIntegral Against Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralAgainstPositive.lean

import Mathlib
import Definitions.hex_9b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntegralAgainstPositive
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
noncomputable section
namespace IntegralAgainstPositive
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end IntegralAgainstPositive
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


