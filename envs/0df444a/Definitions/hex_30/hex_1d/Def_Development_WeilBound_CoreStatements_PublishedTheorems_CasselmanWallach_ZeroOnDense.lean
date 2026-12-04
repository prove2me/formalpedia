-- Prove2me | Definitions.hex_30.hex_1d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ZeroOnDense
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ZeroOnDense
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T12:43:32.853979+00:00
-- url     : https://prove2.me/theorems/301d8994-f059-5e66-baac-54dcfc436eef
-- title:
--   Zero On Dense
-- statement:
--   Definitions and structural lemmas for Zero On Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/ZeroOnDense.lean

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_cc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace
namespace PositivityTheory.CW
namespace DerivativeContinuity
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}
end DerivativeContinuity
end PositivityTheory.CW


