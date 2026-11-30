-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.jnt_du_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:39:07.884133+00:00
-- url     : https://prove2.me/submissions/6079897e-97a0-4db6-b2ae-44d2ee81113c

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (D : D7) (u : D.what₂.Word) (h2 : product_first_zeroth_parts.Conclusion2 D u) (hS : 0 < D.duS u)
    (hT : 2 < (D.mem u).A.T) : 0 < (D.mem u).A.du := by
  have h := h2.1
  have hT' : (2 : ℚ) < ((D.mem u).A.T : ℚ) := by exact_mod_cast hT
  have h1 : (0 : ℚ) < 1 - 1 / (((D.mem u).A.T : ℚ) - 1) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have h3 : (0 : ℚ) < ((D.mem u).A.du : ℚ) := by
    rw [h]
    have : (0 : ℚ) < (D.duS u : ℚ) := by exact_mod_cast hS
    positivity
  exact_mod_cast h3
end Formalism.MainNotions.GlobalTheoryTheory
