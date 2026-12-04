-- Prove2me | Definitions.hex_13.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerLowRank_AnalyticAtUpdateZero
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerLowRank_AnalyticAtUpdateZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:10:17.980804+00:00
-- url     : https://prove2.me/theorems/136754f6-e958-5721-8576-3f94d8eb5129
-- title:
--   Analytic At Update Zero
-- statement:
--   Definitions and structural lemmas for Analytic At Update Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerLowRank/AnalyticAtUpdateZero.lean

import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_ff.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_UnrPDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.Gen.WL
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open scoped TensorProduct Matrix Topology
end PositivityTheory.SiegelWeilFormula.Gen.WL
end


