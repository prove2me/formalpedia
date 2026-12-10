-- Prove2me | solution 1 for GlobalTheory.ClassRank.locPack_d_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T12:20:21.137488+00:00
-- url     : https://prove2.me/submissions/351e3d2b-7c15-468f-9edd-ccac762b2b71

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_91.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRepsSurjective
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_3a.hex_fc.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsRec
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
import Theorems.hex_5a.hex_91.Thm_GlobalTheory_ClassRank_charZero_of_setting
import Theorems.hex_f1.hex_18.Thm_GlobalTheory_ClassRank_d_eq_of_classes
import Theorems.hex_33.hex_5c.Thm_GlobalTheory_ClassRank_card_ssIdx_natW
import Theorems.hex_41.hex_78.Thm_Formalism_BehrendSets_FinalE_trivStab
import Theorems.hex_68.hex_1e.Thm_Formalism_BehrendSets_trivStab
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_5f.hex_43.Thm_Formalism_L2_G_Cmp_clsR_iff
import Theorems.hex_50.hex_57.Thm_Formalism_L2_G_Cmp_clsR_surj
import Theorems.hex_46.hex_b9.Thm_Formalism_L2_G_Cmp_trivStab
import Theorems.hex_e8.hex_55.Thm_Formalism_L2_G_Triv_stabZero_rec
import Theorems.hex_c4.hex_1f.Thm_Formalism_L2_G_Triv_trivStabU_rec
import Theorems.hex_ce.hex_fd.Thm_Formalism_L2_G_isHyperbolicAt_rec_of_placeIdentification
import Theorems.hex_a0.hex_6c.Thm_Formalism_L2_G_isUnit_det_gram0
import Theorems.hex_2e.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_LemB_finrank_forms_level_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_27.hex_a1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_charZero_of_setting_1eaa1a24f3d2
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_66.hex_67.Thm_PI_UnitaryGroupMassFormula_UJClassMass_resChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.L2.G.Model
noncomputable section
open GlobalTheory GlobalTheory.ClassRank
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.G Formalism.L2.Forms GlobalTheory.Mem.LocalPack
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
set_option maxHeartbeats 2000000
namespace GlobalTheory.ClassRank
theorem _root_.solution (D : D7) (L0 : LevelData D) (u : D.what₂.Word) (T : Forms0 D u) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (X : LocPack D u (L0 u) (D.what₂.places.resChar w))
    (r e : ℕ) : (X.gat r e).d = Module.finrank ℂ (D.mem u).A.Mu0 := by
  have hF : IsFractionRing (X.gat r e).O (X.gat r e).Kf := X.hS.frac_O
  have hC : CharZero (X.gat r e).Kf := charZero_of_setting X.hS
  have hH := isHyperbolicAt_rec_of_placeIdentification D u w hg X.I
  have hdet := isUnit_det_gram0 D.sp
  rw [Formalism.L2.GlobalTheoryTheory.LemB.finrank_forms_level_zero T (Triv.stabZero_rec D L0 u),
    d_eq_of_classes (X.gat r e)
      (Cmp.trivStab X.hS r _ _ (k_pred D.R) X.I X.ψ e hdet hH (Triv.trivStabU_rec D L0 u))
      (fun i L => Cmp.clsR (k_pred D.R) X.I hdet i L)
      (fun i i' L L' h h' => Cmp.clsR_iff X.hS r _ _ (k_pred D.R) X.I X.ψ e hdet hH i i' L L' h h')
      (fun c => Cmp.clsR_surj X.hS r _ _ (k_pred D.R) X.I X.ψ e hdet hH c)]
  congr 1
  refine Fintype.prod_equiv (gatRec_pos D u _ X.hS r (L0 u) X.I X.ψ (repP (L0 u) _) e) _ _ fun x => ?_
  exact card_ssIdx_natW ((k_pred D.R).trans (rank_eq_first_level D.R)) _ _ fun _ => rfl
end GlobalTheory.ClassRank
