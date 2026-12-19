-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.exists_bdRec_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:30:02.882488+00:00
-- url     : https://prove2.me/submissions/32392b62-c0c1-44b5-b1f5-c6be1eed441a

import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_56.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelDataRayFieldStatement
import Definitions.hex_c1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevExOfOver
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTiedOfLevEx
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBdRecOfEq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
namespace GlobalTheory.Mem.Top.Bl
theorem _root_.solution {D D' : D7} {O : Obj D} {O' : Obj D'} (h : (⟨D, O⟩ : Σ D : D7, Obj D) = ⟨D', O'⟩)
    (R : Formalism.L2.RecT O'.ex) (c : ℝ) :
    ∃ b : BdRec D O c, (⟨D, O, b⟩ : Σ (D : D7) (O : Obj D), BdRec D O c) = ⟨D', O', R⟩ := by
  cases h
  exact ⟨R, rfl⟩
end GlobalTheory.Mem.Top.Bl
