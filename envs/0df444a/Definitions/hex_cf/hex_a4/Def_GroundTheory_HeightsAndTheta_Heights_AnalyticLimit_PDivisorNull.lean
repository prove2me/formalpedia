-- Prove2me | Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:46:08.3034+00:00
-- url     : https://prove2.me/theorems/cfa44c47-5f69-4f68-81f0-bcc7b9eb82a2
-- title:
--   PDivisor Null
-- statement:
--   Definitions and structural lemmas for PDivisor Null, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PDivisorNull.lean

import Mathlib
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open Metric
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
variable {D : ℕ} {X : Type} [TopologicalSpace X]
end GroundTheory.Heights₂.Heights.AnalyticLimit


