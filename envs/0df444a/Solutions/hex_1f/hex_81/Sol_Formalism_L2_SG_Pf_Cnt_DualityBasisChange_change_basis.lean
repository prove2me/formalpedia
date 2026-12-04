-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.change_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:27.050205+00:00
-- url     : https://prove2.me/submissions/4890c835-e80e-4b12-a0e1-ee3686bc7d7b

import Mathlib
import Definitions.hex_db.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensEqZeroOfNotMem
import Definitions.hex_ea.hex_1b.Def_Lemmata_GeneralBFactThirdAltForm_Imports
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
import Theorems.hex_06.hex_c3.Thm_Bl_DetNormLeProdRows_goal1
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_40.hex_06.Thm_Bl_NearbyExistence_goal1
import Theorems.hex_f6.hex_0f.Thm_Bl_general_b_fact_left_form_goal1
import Theorems.hex_f0.hex_dc.Thm_Bl_general_b_fact_left_rest_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_ea.hex_3f.Thm_Bl_general_b_fact_second_form_goal1
import Theorems.hex_de.hex_23.Thm_Bl_general_b_fact_second_last_goal1
import Theorems.hex_cd.hex_a6.Thm_Bl_general_b_fact_second_rest_goal1
import Theorems.hex_11.hex_f2.Thm_Bl_general_b_fact_second_variant_goal1
import Theorems.hex_a6.hex_28.Thm_Bl_general_b_fact_third_alt_form_goal1
import Theorems.hex_04.hex_f4.Thm_Bl_general_b_fact_third_extra_goal1
import Theorems.hex_8f.hex_20.Thm_Bl_general_b_fact_upper_alt_form_goal1
import Theorems.hex_27.hex_1d.Thm_P2M_Bl_general_b_fact_second_______goal1_d3261d09d138
import Theorems.hex_15.hex_df.Thm_P2M_Bl_general_b_fact_second______goal1_b283150bff17


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [CommRing E] {O : Subring E} {V : Type} [AddCommGroup V] [Module E V]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (g b : ι → V) (hg : LinearIndependent O g)
    (hs : Submodule.span O (Set.range g) = Submodule.span O (Set.range b)) :
    ∃ Q P : Matrix ι ι O, (∀ j, g j = ∑ i, Q i j • b i) ∧ P * Q = 1 := by
  first | exact Bl.general_b_fact_third_alt_form.goal1 .. | (apply Bl.general_b_fact_third_alt_form.goal1 <;> assumption) | (intros; apply Bl.general_b_fact_third_alt_form.goal1 <;> assumption)
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
