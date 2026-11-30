-- Prove2me | Definitions.hex_b0.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimGen
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimGen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:59:46.022183+00:00
-- url     : https://prove2.me/theorems/b044d315-a5b3-5e15-8647-1ff76a841ba3
-- title:
--   Lvl Dim Gen
-- statement:
--   Definitions and structural lemmas for Lvl Dim Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LvlDimGen.lean

import Definitions.hex_80.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LiRenameMon
import Definitions.hex_7a.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiSmulRight
import Definitions.hex_64.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SumFinrankLeOfIndep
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
def preF (j : Fin G.T.t → ℕ) (jp : ℕ) : MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p] :=
  (∏ i, G.Ehat p (r := r) i ^ j i) * G.Eplus p (r := r) ^ jp *
    (∏ i, X (Formalism.GM.M.scalZ N r G.T.t (Fin.castSucc i)) ^ G.T.z i) * X (Formalism.GM.M.scalZ N r G.T.t (Fin.last G.T.t)) ^ G.zPlus
end Gen
end Formalism.MainNotions.G.SymmetricFormBlocks
end


