-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.cptC_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:07:18.226756+00:00
-- url     : https://prove2.me/submissions/03e7c25a-6370-4af9-8e9d-77ddcdaac273

import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Theorems.hex_6a.hex_7a.Thm_Formalism_L2_Fam_ThC_cpt_bas_ex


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
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (V : HSp D) (hV : V.SigOK) (τ : D.what₂.Tau) :
    (cptC V τ)ᴴ * Formalism.UG.Jpq (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 * cptC V τ = gramAt D V τ := by
  unfold cptC
  rw [dif_pos hV]
  exact (cpt_bas_ex V hV τ).choose_spec.1
end Formalism.L2.Fam.ThC
