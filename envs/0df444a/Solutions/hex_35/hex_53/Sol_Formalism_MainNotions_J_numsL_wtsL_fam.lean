-- Prove2me | solution 1 for Formalism.MainNotions.J.numsL_wtsL_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:15:17.416986+00:00
-- url     : https://prove2.me/submissions/8a0b296f-e828-4579-a29c-900b43462117

import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Definitions.hex_f7.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLd
import Definitions.hex_2e.hex_42.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_LenAtT
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Theorems.hex_d7.hex_d4.Thm_Formalism_MainNotions_flipTwoThree_nums_wts_of_tuSize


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
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hT : TuSize Fm) (hDl : DlSize Fm) :
    ∃ Cn₀ : ℝ, ∀ Cn ≥ Cn₀, ∀ cL ≥ (3 : ℝ), ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      NumsL (Fm.D x i) (Fm.L x i) Cn cL ∧ WtsL (Fm.D x i) (Fm.L x i) Cn :=
  flipTwoThree.nums_wts_of_tuSize Fm hT hDl
end Formalism.MainNotions.J
