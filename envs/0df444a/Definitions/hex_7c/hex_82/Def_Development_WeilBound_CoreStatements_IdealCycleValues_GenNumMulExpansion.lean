-- Prove2me | Definitions.hex_7c.hex_82.Def_Development_WeilBound_CoreStatements_IdealCycleValues_GenNumMulExpansion
-- name    : Development_WeilBound_CoreStatements_IdealCycleValues_GenNumMulExpansion
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:54:57.56939+00:00
-- url     : https://prove2.me/theorems/7c82ae6a-a591-50d0-940c-0a231562278a
-- title:
--   Gen Num Mul Expansion
-- statement:
--   Definitions and structural lemmas for Gen Num Mul Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/GenNumMulExpansion.lean

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
import Definitions.hex_01.hex_f6.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntersectionNumbersPermInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num


