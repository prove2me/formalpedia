-- Prove2me | Definitions.hex_79.hex_be.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_DifferentiableAtOfLines
-- name    : Development_WeilBound_CoreStatements_ProjectiveValuations_DifferentiableAtOfLines
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:18:40.792042+00:00
-- url     : https://prove2.me/theorems/79bed77c-43b3-40de-ae10-b05a92df5dde
-- title:
--   Differentiable At Of Lines
-- statement:
--   Definitions and structural lemmas for Differentiable At Of Lines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/DifferentiableAtOfLines.lean

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace DifferentiableLines
open Metric Filter Topology Set Complex
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.RiemannExtensionAnalytic
open scoped Real
end DifferentiableLines


