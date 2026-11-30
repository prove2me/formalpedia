-- Prove2me | Definitions.hex_72.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalBergmanBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalBergmanBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:59:14.989614+00:00
-- url     : https://prove2.me/theorems/722409f8-facb-5643-ac31-53f547a2c901
-- title:
--   PLocal Bergman Bound
-- statement:
--   Definitions and structural lemmas for PLocal Bergman Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalBergmanBound.lean

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_4b.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartBergman
import Definitions.hex_77.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanNorms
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ContDiff
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


