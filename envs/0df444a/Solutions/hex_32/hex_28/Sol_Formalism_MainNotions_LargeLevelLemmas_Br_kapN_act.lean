-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.Br.kapN_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:11:54.587121+00:00
-- url     : https://prove2.me/submissions/27f7a8ea-bdd2-4122-bc07-c2e3f391b770

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_11.hex_b0.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_kap_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
open Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
variable (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i) (S : IdempotentChoiceData N i)
namespace Formalism.MainNotions.LargeLevelLemmas.Br
theorem _root_.solution (B : Matrix (Fin R.r) (Fin R.r) (N.O i)) (v : Fin R.r → KO (N.O i)) :
    Formalism.MainNotions.N.matQ N B (kapN N i v) = kapN N i (relMap (N.O i) (KO (N.O i)) B v) := kap_act (N.O i) (Fin R.r) B _ v
end Formalism.MainNotions.LargeLevelLemmas.Br
