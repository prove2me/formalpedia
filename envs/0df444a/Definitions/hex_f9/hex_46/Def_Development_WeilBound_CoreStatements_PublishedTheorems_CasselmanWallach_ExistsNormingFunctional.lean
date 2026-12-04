-- Prove2me | Definitions.hex_f9.hex_46.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ExistsNormingFunctional
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ExistsNormingFunctional
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:32:53.493316+00:00
-- url     : https://prove2.me/theorems/f9465ddb-70e8-5825-bc28-4c0f7bf01070
-- title:
--   Exists Norming Functional
-- statement:
--   Definitions and structural lemmas for Exists Norming Functional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/ExistsNormingFunctional.lean

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobBdSeminorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
namespace PositivityTheory.CW
namespace ZeroOnDense
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)} {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [T2Space E]
  {p : ℕ → Seminorm ℂ E}
end ZeroOnDense
end PositivityTheory.CW
end


