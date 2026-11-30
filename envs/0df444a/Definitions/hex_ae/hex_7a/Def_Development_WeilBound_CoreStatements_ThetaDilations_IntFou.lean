-- Prove2me | Definitions.hex_ae.hex_7a.Def_Development_WeilBound_CoreStatements_ThetaDilations_IntFou
-- name    : Development_WeilBound_CoreStatements_ThetaDilations_IntFou
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T02:28:19.817187+00:00
-- url     : https://prove2.me/theorems/ae7a5370-8a5e-5814-b3a7-5273c652db7c
-- title:
--   Int Fou
-- statement:
--   Definitions and structural lemmas for Int Fou, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/IntFou.lean

import Definitions.hex_60.hex_12.Def_Development_WeilBound_CoreStatements_ThetaDilations_ProdRho
import Definitions.hex_11.hex_cd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionModularityStatement
import Definitions.hex_2f.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionAutomorphyStatement
import Definitions.hex_ff.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummableStatement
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


