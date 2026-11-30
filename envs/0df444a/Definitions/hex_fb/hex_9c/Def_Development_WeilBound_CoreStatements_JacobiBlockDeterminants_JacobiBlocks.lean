-- Prove2me | Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
-- name    : Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:46:16.573977+00:00
-- url     : https://prove2.me/theorems/fb9c4a47-2cb5-52b8-9f79-dd8f47cff734
-- title:
--   Jacobi Blocks
-- statement:
--   Definitions and structural lemmas for Jacobi Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace HeightCancellation.C4
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open scoped ComplexOrder
variable {p q : ℕ}
def pot (Γ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) (n : ℕ) : ℝ :=
  (1 / 2) * Real.log (leadMinor (wBlock Γ) (min n p)) + (1 / 2) * Real.log (leadMinor (omBlock Γ) (n - p))
end HeightCancellation.C4


