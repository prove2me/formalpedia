-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spCount.rank_eS_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T12:39:27.873824+00:00
-- url     : https://prove2.me/submissions/10f3b0a9-9b5b-4c0d-912f-b0af385b792d

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spCount
variable {M W : Type} [Group M] [AddCommGroup W] [Module ℂ W]
namespace UpperTheory.TNZ.Grp.P_spCount
theorem _root_.solution (H : Subgroup M) (η : M → ℂ) (ρ : Representation ℂ M W)
    (hz : ∀ w ∈ eS H η ρ, w = 0) : Module.rank ℂ ↥(eS H η ρ) = 0 := by
  have h : eS H η ρ = ⊥ := eq_bot_iff.2 fun w hw => (Submodule.mem_bot ℂ).2 (hz w hw)
  rw [h, rank_bot]
end UpperTheory.TNZ.Grp.P_spCount
