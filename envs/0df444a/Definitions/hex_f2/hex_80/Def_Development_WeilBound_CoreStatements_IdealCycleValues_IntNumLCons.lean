-- Prove2me | Definitions.hex_f2.hex_80.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLCons
-- name    : Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLCons
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:30:34.108011+00:00
-- url     : https://prove2.me/theorems/f280afe0-136c-4e29-9c04-26891f00d497
-- title:
--   Int Num LCons
-- statement:
--   Definitions and structural lemmas for Int Num LCons, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLCons.lean

import Mathlib
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR


