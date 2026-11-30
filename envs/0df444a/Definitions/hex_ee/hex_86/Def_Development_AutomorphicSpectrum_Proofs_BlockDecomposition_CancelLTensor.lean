-- Prove2me | Definitions.hex_ee.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CancelLTensor
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CancelLTensor
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:56:38.404581+00:00
-- url     : https://prove2.me/theorems/ee861d57-e35a-5597-a68e-113c48212d40
-- title:
--   Cancel LTensor
-- statement:
--   Definitions and structural lemmas for Cancel LTensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CancelLTensor.lean

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfFacts
import Definitions.hex_f8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodBaseChange
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
namespace GlobalTheory.CompanionTheory.CovComp
end GlobalTheory.CompanionTheory.CovComp


