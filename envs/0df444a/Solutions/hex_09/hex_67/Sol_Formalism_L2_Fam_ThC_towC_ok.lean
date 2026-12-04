-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.towC_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:43.761798+00:00
-- url     : https://prove2.me/submissions/949ba55b-58f5-40e1-9524-3f7505873280

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
import Theorems.hex_c6.hex_ba.Thm_Formalism_L2_Fam_ThC_towC_rec
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (t j : ℕ) : ((towC D t).Ys j).SigOK := by
  by_cases e : t = D.R.t
  · subst e
    rw [towC_rec]
    exact D.sp.Y_sig j
  · unfold towC
    rw [dif_neg e]
    exact dSpace_sigOK star_isIntegral _ _ (nu_le D.R t j)
end Formalism.L2.Fam.ThC
