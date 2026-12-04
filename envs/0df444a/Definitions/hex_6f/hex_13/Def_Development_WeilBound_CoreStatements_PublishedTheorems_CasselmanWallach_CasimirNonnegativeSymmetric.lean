-- Prove2me | Definitions.hex_6f.hex_13.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasimirNonnegativeSymmetric
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasimirNonnegativeSymmetric
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:00.88568+00:00
-- url     : https://prove2.me/theorems/6f1334cf-153d-5fcc-af47-595837899294
-- title:
--   Casimir Nonnegative Symmetric
-- statement:
--   Definitions and structural lemmas for Casimir Nonnegative Symmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasimirNonnegativeSymmetric.lean

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
namespace PositivityTheory.CW.SeminormApproximation
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)} {E : Type} [AddCommGroup E] [Module ℂ E]
end PositivityTheory.CW.SeminormApproximation
namespace PositivityTheory.CW
end PositivityTheory.CW
end


