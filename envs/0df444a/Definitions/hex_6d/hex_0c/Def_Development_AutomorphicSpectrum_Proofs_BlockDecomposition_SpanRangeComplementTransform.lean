-- Prove2me | Definitions.hex_6d.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanRangeComplementTransform
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanRangeComplementTransform
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:23:22.742564+00:00
-- url     : https://prove2.me/theorems/6d0c4f08-c4ef-5d31-8722-4a076aae97a6
-- title:
--   Span Range Complement Transform
-- statement:
--   Definitions and structural lemmas for Span Range Complement Transform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpanRangeComplementTransform.lean

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
namespace GlobalTheory.CompanionTheory.BruhatCell
variable {K : Type} [Field K]
end GlobalTheory.CompanionTheory.BruhatCell


