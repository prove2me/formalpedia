-- Prove2me | Definitions.hex_a0.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NormFockLe
-- name    : Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NormFockLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T12:21:30.089966+00:00
-- url     : https://prove2.me/theorems/a096a9f1-2a38-5c94-8723-01a73db61311
-- title:
--   Norm Fock Le
-- statement:
--   Definitions and structural lemmas for Norm Fock Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/NormFockLe.lean

import Definitions.hex_2f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LvlDef
import Definitions.hex_f5.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2Proved
import Definitions.hex_46.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinPosEqCast
import Definitions.hex_de.hex_c1.Def_Formalism_MahlerMeasure_FinalM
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
open MvPolynomial Finset Formalism.GM Formalism.GM.M.PhiIntegrality
section Ops
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} {r : ℕ}
end Ops
end Formalism.MainNotions.G.GramWindowAlt
end


