-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:16:41.52721+00:00
-- url     : https://prove2.me/submissions/36cdb166-73b7-4e24-95d3-780d7e36b15a

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_40.hex_06.Thm_Bl_NearbyExistence_goal1
import Theorems.hex_f6.hex_0f.Thm_Bl_general_b_fact_left_form_goal1
import Theorems.hex_2a.hex_79.Thm_Bl_general_b_fact_left_last_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_cd.hex_a6.Thm_Bl_general_b_fact_second_rest_goal1
import Theorems.hex_32.hex_c5.Thm_Bl_general_b_fact_third_alt_goal1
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
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.L2.GlobalTheoryTheory.DivPassage
theorem _root_.solution {n : ℕ} (R : Submodule (𝓞 K) (Fin n → K)) (x : Fin n → K)
    (hx : x ∈ Submodule.span K (R : Set (Fin n → K))) : ∃ d : 𝓞 K, d ≠ 0 ∧ d • x ∈ R := by
  first | exact Bl.general_b_fact_third_alt.goal1 .. | (apply Bl.general_b_fact_third_alt.goal1 <;> assumption) | (intros; apply Bl.general_b_fact_third_alt.goal1 <;> assumption)
end Formalism.L2.GlobalTheoryTheory.DivPassage
