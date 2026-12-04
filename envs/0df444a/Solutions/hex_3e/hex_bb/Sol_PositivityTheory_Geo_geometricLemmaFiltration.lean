-- Prove2me | solution 1 for PositivityTheory.Geo.geometricLemmaFiltration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:12:03.398896+00:00
-- url     : https://prove2.me/submissions/e64bdec8-7037-46ec-8aa6-62b7c7d4b359

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetOfInducedFiltration
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Theorems.hex_62.hex_68.Thm_GlobalTheory_CompanionTheory_GeoAssembly_jacquetOfInducedFiltration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.Geo
theorem _root_.solution : GlobalTheory.Published.GeometricLemmaFiltration :=
  fun k _ _ _ _ => GlobalTheory.CompanionTheory.GeoAssembly.jacquetOfInducedFiltration k
end PositivityTheory.Geo
