-- Prove2me | Definitions.hex_b6.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ValFactSumLe
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ValFactSumLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T19:11:54.973022+00:00
-- url     : https://prove2.me/theorems/b6adac9e-272b-5ad2-9298-9a3a232f2997
-- title:
--   Val Fact Sum Le
-- statement:
--   Definitions and structural lemmas for Val Fact Sum Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ValFactSumLe.lean

import Definitions.hex_3c.hex_64.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfNumericBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open Finset Formalism.GM Formalism.GM.M
open scoped Nat
section Arith
variable (p : ℕ) [hp : Fact p.Prime]
end Arith
section Block
variable (p : ℕ) [hp : Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)
def letOf : M.BVar N r G.T.t → Fin (N + 1)
  | Sum.inl (a', _) => a'
  | Sum.inr (i, false) => zLet G i
  | Sum.inr (i, true) => sLet G i
end Block
end Formalism.MainNotions.G.SymmetricFormBlocks
end


