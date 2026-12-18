-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.CharacterConductorBound.lv_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T10:51:23.828269+00:00
-- url     : https://prove2.me/submissions/af51a99b-999c-48e5-af77-06d2143101d5

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_9f.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CharacterConductorBound
import Theorems.hex_8d.hex_37.Thm_UpperTheory_TNZ_Grp_CharacterConductorBound_exists_level
import Theorems.hex_e9.hex_3a.Thm_UpperTheory_TNZ_Grp_CharacterConductorBound_cond_mem
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_24.hex_c9.Thm_Formalism_L2_NG_exists_level
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_71.hex_d6.Thm_GlobalTheory_Ex_FibIso_exists_level
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_ExpCmp_exists_level
import Theorems.hex_8b.hex_ce.Thm_GlobalTheory_LN_PreUnique_exists_level
import Theorems.hex_dd.hex_f5.Thm_GlobalTheory_LevelPullIso_exists_level
import Theorems.hex_59.hex_a6.Thm_GlobalTheory_MemLoc_FrobLaws_exists_level
import Theorems.hex_67.hex_09.Thm_GlobalTheory_PrimeToNormalVanishing_exists_level
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_SS_MaxUnr_exists_level
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_cb.hex_8d.Thm_GlobalTheory_ThetaSysOfObj_exists_level
import Theorems.hex_11.hex_7a.Thm_GlobalTheory_TripleTheta_exists_level
import Theorems.hex_48.hex_31.Thm_GlobalTheory_TwistChoice_exists_level
import Theorems.hex_16.hex_36.Thm_GlobalTheory_UT_PullDescent_exists_level
import Theorems.hex_63.hex_e3.Thm_GlobalTheory_UU_TwistNonvan_exists_level
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_7b.hex_6c.Thm_GlobalTheory_ZH_LabelKernel_exists_level
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.CharacterConductorBound
variable {n : ℕ} (G : Grp k n)
namespace UpperTheory.TNZ.Grp.CharacterConductorBound
theorem _root_.solution (a : Fin G.s) : cond (res (G.μ a)) ∈ Lv (res (G.μ a)) :=
  cond_mem _ (exists_level _ (G.smooth a))
end UpperTheory.TNZ.Grp.CharacterConductorBound
