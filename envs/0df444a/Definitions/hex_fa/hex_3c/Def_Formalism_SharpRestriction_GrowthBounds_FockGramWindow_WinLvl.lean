-- Prove2me | Definitions.hex_fa.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_WinLvl
-- name    : Formalism_SharpRestriction_GrowthBounds_FockGramWindow_WinLvl
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T12:27:04.142271+00:00
-- url     : https://prove2.me/theorems/fa3c5fa1-c435-56d4-bd49-cc953366bb32
-- title:
--   Win Lvl
-- statement:
--   Definitions and structural lemmas for Win Lvl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/WinLvl.lean

import Definitions.hex_0f.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LettersAtUPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM Formalism.GM.M.PhiIntegrality Formalism.MainNotions.G.SymmetricFormBlocks
open scoped Nat
section Lvl
variable (p : ℕ) [hp : Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)
end Lvl
end Formalism.MainNotions.G.GramWindowAlt
end


