-- Prove2me | solution 1 for PI.PairCorankPos.W.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:45:55.937696+00:00
-- url     : https://prove2.me/submissions/69829152-99f9-4a26-b2b4-6a34d2d95a23

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_26.hex_9f.Def_Lemmata_GeneralBFactLeftAlt_Imports
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_79.hex_dc.Thm_Bl_general_b_fact_left_alt_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.PairCorankPos.W
theorem _root_.solution {S : HSpace E} (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ)
    (v : S.V) : ∃ c : 𝓞 E, c ≠ 0 ∧ c • v ∈ Λ := by
  first | exact Bl.general_b_fact_left_alt.goal1 .. | (apply Bl.general_b_fact_left_alt.goal1 <;> assumption) | (intros; apply Bl.general_b_fact_left_alt.goal1 <;> assumption) | (apply @Bl.general_b_fact_left_alt.goal1 <;> assumption) | (intros; apply @Bl.general_b_fact_left_alt.goal1 <;> assumption) | (apply @Bl.general_b_fact_left_alt.goal1 <;> first | assumption | infer_instance)
end PI.PairCorankPos.W
