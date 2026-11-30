-- Prove2me | Definitions.hex_2e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KerDiagBasisIndep
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_KerDiagBasisIndep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:57:08.525153+00:00
-- url     : https://prove2.me/theorems/2e04e2d3-6a1a-5b2f-863e-dfd04e668a81
-- title:
--   Ker Diag Basis Indep
-- statement:
--   Definitions and structural lemmas for Ker Diag Basis Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KerDiagBasisIndep.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_82.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtAeEqContRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.Dec
end GlobalTheory.Dec


