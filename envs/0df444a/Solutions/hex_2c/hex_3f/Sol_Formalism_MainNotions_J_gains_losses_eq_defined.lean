-- Prove2me | solution 1 for Formalism.MainNotions.J.gains_losses_eq_defined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:00:20.08821+00:00
-- url     : https://prove2.me/submissions/4ea83be6-6a9b-495f-8ea3-2a38c3cae6bb

import Definitions.hex_62.hex_b2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLj
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Theorems.hex_ab.hex_a2.Thm_Formalism_MainNotions_WeightDegreeSizes_stmtZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution (Gi : Formalism.MainNotions.G.Inst D L) (K : Formalism.MainNotions.G.Consts) (X : ErrX D) (c : ErrC)
    (hF : ∀ w, Formalism.MainNotions.G.ParametersFill Gi K w) (hE : L.EDef X K c) : Formalism.MainNotions.LocalQuadraticParts.ZeroGainAbove L := stmtZ Gi K X c hF hE
end Formalism.MainNotions.J
