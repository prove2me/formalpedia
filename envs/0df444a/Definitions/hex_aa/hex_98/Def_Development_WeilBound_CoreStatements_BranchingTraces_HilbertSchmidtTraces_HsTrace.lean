-- Prove2me | Definitions.hex_aa.hex_98.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_HsTrace
-- name    : Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_HsTrace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:50.758752+00:00
-- url     : https://prove2.me/theorems/aa986a1e-f861-5682-9ed8-fd44465746e4
-- title:
--   Hs Trace
-- statement:
--   Definitions and structural lemmas for Hs Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/HsTrace.lean

import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
namespace PositivityTheory.UnitaryDecomposition.X4
end PositivityTheory.UnitaryDecomposition.X4


