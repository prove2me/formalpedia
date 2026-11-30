-- Prove2me | Definitions.hex_ee.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsInverse
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_ExistsInverse
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:09:45.894527+00:00
-- url     : https://prove2.me/theorems/eefa2f0e-4c8e-53e7-9c98-dd6883c25c1b
-- title:
--   Exists Inverse
-- statement:
--   Definitions and structural lemmas for Exists Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsInverse.lean

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_66.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalyticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace RootFieldNumerics.Bh
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end RootFieldNumerics.Bh


