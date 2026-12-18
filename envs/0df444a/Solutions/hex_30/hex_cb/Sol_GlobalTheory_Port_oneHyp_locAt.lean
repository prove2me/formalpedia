-- Prove2me | solution 1 for GlobalTheory.Port.oneHyp_locAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T21:49:13.205242+00:00
-- url     : https://prove2.me/submissions/29fb9bca-bd10-4549-9c1d-7f7949eb501b

import Mathlib
import Definitions.hex_80.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_ClsSEqIffExistsLevCSmul
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Definitions.hex_56.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_2c.hex_0a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CompanionOfBaseTied
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
import Definitions.hex_d9.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StabilisesColumnBaseLatticeIffFirstFactor
import Theorems.hex_43.hex_b6.Thm_GlobalTheory_Port_gamI_inj_locAt
import Theorems.hex_f4.hex_6c.Thm_GlobalTheory_Port_gamOnto_locAt
import Theorems.hex_80.hex_5f.Thm_GlobalTheory_Port_compInj_locAt
import Theorems.hex_1c.hex_04.Thm_GlobalTheory_Port_locHypC_locAt
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_f6.hex_b9.Thm_Formalism_L2_G_Cmp_CmpMaps_inj
import Theorems.hex_a6.hex_27.Thm_Formalism_L2_G_Cmp_gramN_zero
import Theorems.hex_1f.hex_98.Thm_Formalism_L2_G_Cmp_locAt_UJ
import Theorems.hex_79.hex_10.Thm_Formalism_L2_G_Cmp_locAt_actB
import Theorems.hex_ce.hex_71.Thm_Formalism_L2_G_Cmp_mem_map_conj
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_e4.hex_b2.Thm_Formalism_L2_G_bad_notOver
import Theorems.hex_08.hex_d4.Thm_Formalism_L2_G_bc_reGL
import Theorems.hex_11.hex_11.Thm_Formalism_L2_G_comp_re
import Theorems.hex_df.hex_43.Thm_Formalism_L2_G_locGood_locAt
import Theorems.hex_37.hex_65.Thm_Formalism_L2_G_locHyp_locAt
import Theorems.hex_a3.hex_07.Thm_Formalism_L2_G_locInt_locAt
import Theorems.hex_a1.hex_af.Thm_Formalism_L2_G_mem_awayP_iff
import Theorems.hex_c9.hex_4d.Thm_Formalism_L2_G_reGL_mem_UPts
import Theorems.hex_6c.hex_e2.Thm_Formalism_MainNotions_G_CmpJ_CmpUpMu_inj
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_87.hex_82.Thm_PI_TOW_LiftW_inj
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.L2 Formalism.L2.G Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.Herm.Herm0 D) (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) (hU : SameUloc X T u)
  (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (B : GL (Fin D.R.k) D.host.E)
set_option maxHeartbeats 4000000
include hU
namespace GlobalTheory.Port
theorem _root_.solution (hB : FrRat X u w hg B) (hT : HypT (X.g u w hg)) (hTc : HypTC (X.g u w hg)) :
    OneHyp ((T u).cls0).toChart.lev (locAt X u w hg B) ((T u).cls0).toChart.y where
  y_bij := ((T u).cls0).y_bij
  good := locGood_locAt X u w hg B
  int := locInt_locAt X u w hg B
  hypP := locHyp_locAt X T u hU w hg B hB hT
  hypC := locHypC_locAt X T u hU w hg B hB hTc
  bad_p := bad_notOver u w hg
  actB := locAt_actB u w hg B hB
  comp := fun x => by
    obtain ⟨i, γ, k, hγ, hk, hkU, e⟩ := comp_re (rank_eq_first_level D.R) D.sp.cm.sig D.sp.gram0 _ (gramN_zero D) (X.g u w hg).yG
      (Formalism.L2.Herm.awayFrom₂ (X.lev0 u) (D.what₂.places.resChar w)) (X.g u w hg).yG_bij.2 x
    refine ⟨i, γ, reGL (rank_eq_first_level D.R) _ k, hγ, reGL_mem_UPts (rank_eq_first_level D.R) D.sp.cm.sig D.sp.gram0 _ (gramN_zero D) _ _ hkU, e,
      fun w' hw' => ?_⟩
    rw [bc_reGL]
    show _ ∈ ((T u).cls0).lev.Uloc w'
    rw [hU w']
    exact Subgroup.mem_map.2 ⟨_, ((mem_awayP_iff _ _ k).1 hk).2 w' hw', rfl⟩
  gam := fun i γ => by
    have h1 : (((X.g u w hg).yG i).1)⁻¹ * bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
        ((X.g u w hg).gamI i γ).1 * ((X.g u w hg).yG i).1 ∈ Formalism.L2.Herm.awayFrom₂ (X.lev0 u) (D.what₂.places.resChar w) :=
      (mem_map_conj _ _ _).1 (((X.g u w hg).gamI_range i _).1 ⟨γ, rfl⟩)
    have e : ((locAt X u w hg B).yG i)⁻¹ * bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
        ((locAt X u w hg B).gamI i γ) * (locAt X u w hg B).yG i = reGL (rank_eq_first_level D.R) _ ((((X.g u w hg).yG i).1)⁻¹ *
          bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) ((X.g u w hg).gamI i γ).1 * ((X.g u w hg).yG i).1) := by
      rw [map_mul, map_mul, map_inv, ← bc_reGL]
      rfl
    rw [e]
    obtain ⟨h2, h3⟩ := (mem_awayP_iff _ _ _).1 h1
    refine ⟨reGL_mem_UPts (rank_eq_first_level D.R) D.sp.cm.sig D.sp.gram0 _ (gramN_zero D) _ _ h2, fun w' hw' => ?_⟩
    rw [bc_reGL]
    show _ ∈ ((T u).cls0).lev.Uloc w'
    rw [hU w']
    exact Subgroup.mem_map.2 ⟨_, h3 w' hw', rfl⟩
  gamU := locAt_UJ u w hg B
  inj := gamI_inj_locAt X u w hg B
  onto := gamOnto_locAt X T u hU w hg B
  cinj := compInj_locAt X T u hU w hg B
end GlobalTheory.Port
