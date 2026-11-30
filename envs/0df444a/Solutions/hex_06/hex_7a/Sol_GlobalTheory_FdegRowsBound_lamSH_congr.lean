-- Prove2me | solution 1 for GlobalTheory.FdegRowsBound.lamSH_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:46:53.100149+00:00
-- url     : https://prove2.me/submissions/c7cf0fa7-0c1e-44d7-87da-09e308b45007

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermonde

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.FdegRowsBound
open Finset
namespace GlobalTheory.FdegRowsBound
theorem _root_.solution (R : Ranks) (P Q : HCParam R) (hv : Q.v = P.v) (hb : Q.b = P.b) :
    Formalism.MainNotions.S.lamSH R P = Formalism.MainNotions.S.lamSH R Q := by
  unfold Formalism.MainNotions.S.lamSH Formalism.MainNotions.S.lamS; rw [hv, hb]
end GlobalTheory.FdegRowsBound
