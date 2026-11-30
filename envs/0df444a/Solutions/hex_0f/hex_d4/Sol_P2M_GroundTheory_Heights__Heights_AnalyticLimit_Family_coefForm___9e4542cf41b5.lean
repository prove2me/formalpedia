-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm___9e4542cf41b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:42.028262+00:00
-- url     : https://prove2.me/submissions/45671a69-81c0-44d1-b98a-5c2d999eb30d

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_14.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_lincomb___d6eca3b5a7b8
import Theorems.hex_0e.hex_14.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_locPot_add___5019fd99b813
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace Family
theorem _root_.solution (F : Family A) (a : LocPot X) (x : Option (Fin F.m) → ℝ) (t : ℝ)
    (z y : X) : (F.coefForm a x t).φ z y = (F.coefRefForm a x).φ z y + F.coefWeight x t y := by
  simp only [Family.coefForm, Family.coefRefForm, Family.coefWeight, Family.chernForm, locPot_add_φ,
    lincomb_φ, LocPot.rsmul, LocPot.ofFun, mul_add, Finset.sum_add_distrib]
  ring
end Family
end GroundTheory.Heights₂.Heights.AnalyticLimit
