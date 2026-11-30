-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.mu0Tie_of_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:47:07.850472+00:00
-- url     : https://prove2.me/submissions/b41e448a-2d8b-46e5-afa9-2e8884210ba8

import Definitions.hex_d2.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_AdmittedWeylDimension
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_8c.hex_77.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CountHypothesesIffText
import Theorems.hex_b7.hex_4c.Thm_Formalism_MainNotions_StandardLattice_lemma_CL_rank_holds
import Theorems.hex_28.hex_4a.Thm_Formalism_MainNotions_StandardLattice_mu0Tie_of_CL
import Theorems.hex_7e.hex_5a.Thm_Formalism_MainNotions_StandardLattice_trivStab_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset Formalism.MainNotions.S
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (Lv : LevelData D) (h17 : adm17 D Lv) (hp : Conclusion4p D Lv) (hg : GBig D)
    (hW : AdmittedWeylDimension D) (u : D.what₂.Word) (X : ColRep D Lv u) (hX : BaseWeightColumnCondition D Lv u X) : Mu0Tie D u :=
  mu0Tie_of_CL D Lv (lemma_CL_rank_holds D Lv) hW u (trivStab_of D Lv h17 hp hg u) X hX
end Formalism.MainNotions.StandardLattice
