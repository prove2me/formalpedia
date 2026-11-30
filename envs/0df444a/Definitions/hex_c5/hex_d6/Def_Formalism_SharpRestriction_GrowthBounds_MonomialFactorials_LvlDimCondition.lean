-- Prove2me | Definitions.hex_c5.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimCondition
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimCondition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:01:48.169846+00:00
-- url     : https://prove2.me/theorems/c5d69ca5-49fb-5c7e-834d-c09adce5d773
-- title:
--   Lvl Dim Condition
-- statement:
--   Definitions and structural lemmas for Lvl Dim Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LvlDimCondition.lean

import Definitions.hex_b0.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimGen
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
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
open MvPolynomial Finset
section Gen
variable {p : ℕ} [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)
end Gen
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
end Formalism.MainNotions.G.SymmetricFormBlocks
end


