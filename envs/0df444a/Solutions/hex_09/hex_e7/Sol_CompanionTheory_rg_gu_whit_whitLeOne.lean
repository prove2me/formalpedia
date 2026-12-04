-- Prove2me | solution 1 for CompanionTheory.rg.gu.whit.whitLeOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:54.977371+00:00
-- url     : https://prove2.me/submissions/91e932f7-1ae8-4638-bb26-37afb86f187a

import Mathlib
import Definitions.hex_6e.hex_c7.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_WhitLeOneOfDict
import Definitions.hex_50.hex_09.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_UnipBEqUnipotent
import Definitions.hex_71.hex_e3.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_RankDual
import Definitions.hex_e7.hex_1f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_WhitCuspOfSegCuspGeneric
import Theorems.hex_03.hex_0a.Thm_CompanionTheory_rg_gu_whit_isAdmissible_iff
import Theorems.hex_74.hex_72.Thm_CompanionTheory_rg_gu_whit_rank_twJacquet_le_one_iff
import Theorems.hex_90.hex_69.Thm_CompanionTheory_rg_gu_whit_unipB_eq_unipotent
import Theorems.hex_59.hex_56.Thm_CompanionTheory_rg_gu_whit_whitChar_eq_psiN
import Theorems.hex_f4.hex_4e.Thm_CompanionTheory_rg_gu_whit_whitLeOne_of_dict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open CompanionTheory CompanionTheory.rg CompanionTheory.rg.gu CompanionTheory.rg.gu.whit
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.rg.gu.whit
theorem _root_.solution : GlobalTheory.BZMir.Whit.WhitLeOne k :=
  whitLeOne_of_dict k (unipB_eq_unipotent k) (whitChar_eq_psiN k)
    (fun ρ N θ => rank_twJacquet_le_one_iff ρ N θ) (fun ρ => isAdmissible_iff ρ)
end CompanionTheory.rg.gu.whit
