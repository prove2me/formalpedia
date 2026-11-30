-- Prove2me | Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
-- name    : GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:08:01.770723+00:00
-- url     : https://prove2.me/theorems/57ed16e5-d00a-4ee8-be3b-1729932539aa
-- title:
--   PZonal Height Reduction
-- statement:
--   Definitions and structural lemmas for PZonal Height Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
abbrev heightLongitudeMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))
end
end GroundTheory.Heights₂.Heights.FlagBundles


