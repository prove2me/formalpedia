-- Prove2me | Definitions.hex_bd.hex_b5.Def_Development_WeilBound_CoreStatements_ThetaDilations_FstarDil
-- name    : Development_WeilBound_CoreStatements_ThetaDilations_FstarDil
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T03:17:04.016344+00:00
-- url     : https://prove2.me/theorems/bdb52418-801e-54a2-abcd-1988b1427428
-- title:
--   Fstar Dil
-- statement:
--   Definitions and structural lemmas for Fstar Dil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/FstarDil.lean

import Definitions.hex_ae.hex_7a.Def_Development_WeilBound_CoreStatements_ThetaDilations_IntFou
import Definitions.hex_4d.hex_a2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionGrowthBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
namespace PositivityTheory.PlacePermOperatorBicommutantSpan
end PositivityTheory.PlacePermOperatorBicommutantSpan


