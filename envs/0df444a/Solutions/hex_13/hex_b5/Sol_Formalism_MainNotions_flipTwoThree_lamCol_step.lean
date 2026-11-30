-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.lamCol_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:33:51.794239+00:00
-- url     : https://prove2.me/submissions/07c4be30-07f7-494f-8232-5b4e9c863209

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_b4.hex_35.Thm_Formalism_MainNotions_flipTwoThree_hc_u_step
import Theorems.hex_62.hex_46.Thm_Formalism_MainNotions_flipTwoThree_lamCol_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (i : ℕ) (hi : i + 1 < D.R.k) :
    lamCol D u τ (i + 1) ≤ lamCol D u τ i := by
  rw [lamCol_eq D u τ (i + 1) hi, lamCol_eq D u τ i (by omega)]
  have := hc_u_step (D.hcW u τ) i hi
  push_cast
  linarith
end Formalism.MainNotions.flipTwoThree
