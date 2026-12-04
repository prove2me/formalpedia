-- Prove2me | Definitions.hex_06.hex_61.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasimirNonnegative
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasimirNonnegative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:35:14.605157+00:00
-- url     : https://prove2.me/theorems/0661ee2e-96e4-56fa-b2cc-6d6be48012a5
-- title:
--   Casimir Nonnegative
-- statement:
--   Definitions and structural lemmas for Casimir Nonnegative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasimirNonnegative.lean

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
namespace PositivityTheory.CW.DerivativeRepresentation
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end PositivityTheory.CW.DerivativeRepresentation
namespace PositivityTheory.CW
end PositivityTheory.CW


