-- Prove2me | Definitions.hex_0f.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LettersAtUPos
-- name    : Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LettersAtUPos
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T12:25:54.62222+00:00
-- url     : https://prove2.me/theorems/0f35f478-f151-530a-8d11-e828e9425655
-- title:
--   Letters At UPos
-- statement:
--   Definitions and structural lemmas for Letters At UPos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/LettersAtUPos.lean

import Definitions.hex_a0.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NormFockLe
import Definitions.hex_73.hex_c5.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamLead
import Definitions.hex_94.hex_a8.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_SSDirect
import Definitions.hex_5f.hex_21.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_SmulMemOfNorm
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
section Lat
variable (p : ℕ) [hp : Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)
def dJ (j : Fin G.T.t → ℕ) (jp : ℕ) (a : Fin (N + 1)) : ℕ :=
  chDeg (G.lettersAt j jp) a + (if Fin.last N = a then G.B - jp else 0)
end Lat
end Formalism.MainNotions.G.GramWindowAlt
end


