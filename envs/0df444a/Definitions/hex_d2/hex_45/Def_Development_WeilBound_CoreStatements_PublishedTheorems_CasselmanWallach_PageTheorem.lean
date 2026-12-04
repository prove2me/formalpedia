-- Prove2me | Definitions.hex_d2.hex_45.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_PageTheorem
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_PageTheorem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:15.646522+00:00
-- url     : https://prove2.me/theorems/d2458c1e-b3e0-5294-a6ca-de219f65e359
-- title:
--   Page Theorem
-- statement:
--   Definitions and structural lemmas for Page Theorem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean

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
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined Filter Topology
namespace PositivityTheory.CW.PageTheorem
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
section Main
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [T2Space E] {p : ℕ → Seminorm ℂ E}
end Main
end PositivityTheory.CW.PageTheorem
namespace PositivityTheory.CW
open PageTheorem
end PositivityTheory.CW


