-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Wd11.freeOf2_rmatrix_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T13:08:39.840129+00:00
-- url     : https://prove2.me/submissions/f6789feb-ec97-4e33-9698-0c3e0eb220a7

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Theorems.hex_60.hex_ad.Thm_Formalism_FourierDecayAlt_P_Wd11_rht_entry_comm
import Theorems.hex_3e.hex_4a.Thm_Formalism_FourierDecayAlt_P_Wd1_eU_comm_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd11
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.Wd1
variable {K A S : Type} [Field K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
  [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.Wd11
theorem _root_.solution {a c : S} (h : c ≠ a) (D : K) : FreeOf2 c (Rht0 a D : M2 (SlopeTestRemainingChoices S A)) :=
  fun i j k l => rht_entry_comm (fun m n => (eU_comm_of_ne h k l m n).symm) D i j
end Formalism.FourierDecayAlt.P.Wd11
