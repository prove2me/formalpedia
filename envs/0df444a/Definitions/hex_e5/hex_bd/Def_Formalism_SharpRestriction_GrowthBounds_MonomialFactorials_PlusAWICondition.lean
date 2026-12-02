-- Prove2me | Definitions.hex_e5.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:31.413798+00:00
-- url     : https://prove2.me/theorems/e5bdea8d-7e08-5266-87c7-b27bba674164
-- title:
--   Plus AWICondition
-- statement:
--   Definitions and structural lemmas for Plus AWICondition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PlusAWICondition.lean

import Definitions.hex_7a.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiSmulRight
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
open MvPolynomial Finset Formalism.GM.ProjS
section Level
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)
end Level
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
end Formalism.MainNotions.G.SymmetricFormBlocks
end


