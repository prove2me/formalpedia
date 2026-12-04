-- Prove2me | Definitions.hex_a0.hex_da.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_ColSq
-- name    : Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_ColSq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:39:24.889835+00:00
-- url     : https://prove2.me/theorems/a0da7c7e-f158-51c5-bd48-35fe26e1094c
-- title:
--   Col Sq
-- statement:
--   Definitions and structural lemmas for Col Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/ColSq.lean

import Definitions.hex_79.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HeBranching
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace
namespace HilbertSchmidtTraceGeometry
end HilbertSchmidtTraceGeometry


