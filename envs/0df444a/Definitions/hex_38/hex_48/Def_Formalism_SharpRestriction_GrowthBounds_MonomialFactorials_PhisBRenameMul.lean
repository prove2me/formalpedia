-- Prove2me | Definitions.hex_38.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBRenameMul
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBRenameMul
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:25:51.857037+00:00
-- url     : https://prove2.me/theorems/384856e9-2130-5df1-8913-6b88ab8b02ba
-- title:
--   Phis BRename Mul
-- statement:
--   Definitions and structural lemmas for Phis BRename Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PhisBRenameMul.lean

import Definitions.hex_8c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusAOf
import Definitions.hex_c9.hex_c7.Def_Formalism_PolynomialDimension_MultinomialDepth_TieOps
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
open MvPolynomial
section Free
variable {k σ : Type} [Field k] {r : ℕ}
end Free
section Level
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)
end Level
end Formalism.MainNotions.G.SymmetricFormBlocks
end


