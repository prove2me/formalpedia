-- Prove2me | solution 2 for GlobalTheory.NormPullExp.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:01:46.372189+00:00
-- url     : https://prove2.me/submissions/e5e30136-e9b0-42f9-a3aa-d16c83c9be58

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalisedPullbackSectionExpandsFamily
import Theorems.hex_6e.hex_1a.Thm_GlobalTheory_NormPullExp_exists_transport
import Theorems.hex_87.hex_7e.Thm_GlobalTheory_NormPullExp_rig_val
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_c1.hex_ad.Thm_GlobalTheory_BoxFamily_rig_val
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_7b.hex_97.Thm_GlobalTheory_ExpUniq_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_bd.hex_cd.Thm_GlobalTheory_GenericCross_main
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_bb.hex_51.Thm_GlobalTheory_MixedCross_main
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_43.hex_8f.Thm_GlobalTheory_PrimeSection_exists_transport
import Theorems.hex_6f.hex_8b.Thm_GlobalTheory_PullBaseChange_main
import Theorems.hex_8f.hex_f0.Thm_GlobalTheory_PullComb_main
import Theorems.hex_a2.hex_f9.Thm_GlobalTheory_PullExpField_main
import Theorems.hex_d3.hex_74.Thm_GlobalTheory_PullExpInt_main
import Theorems.hex_cf.hex_26.Thm_GlobalTheory_PullExpLoc_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_aa.hex_09.Thm_GlobalTheory_UnifUniq_exists_transport
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_fd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.NormPullExp
variable {S₁ S₂ S' Y : Scheme.{0}} {G₁ : Over S₁} {G₂ : Over S₂} {G' : Over S'} [GrpObj G₁] [IsCommMonObj G₁]
  [GrpObj G₂] [IsCommMonObj G₂] [GrpObj G'] [IsCommMonObj G']
namespace GlobalTheory.NormPullExp
theorem _root_.solution (L₁ : RigLB G₁) (L₂ : RigLB G₂) (L' : RigLB G') {F₁ : G'.left ⟶ G₁.left} {F₂ : G'.left ⟶ G₂.left}
    {e₁ : (𝟙_ (Over S')).left ⟶ (𝟙_ (Over S₁)).left} {e₂ : (𝟙_ (Over S')).left ⟶ (𝟙_ (Over S₂)).left}
    {w₁ : LB.Iso L'.L (L₁.L.pull F₁)} {w₂ : LB.Iso L'.L (L₂.L.pull F₂)} (hw₁ : PGen w₁) (hw₂ : PGen w₂)
    (he₁ : eSec G' ≫ F₁ = e₁ ≫ eSec G₁) (he₂ : eSec G' ≫ F₂ = e₂ ≫ eSec G₂)
    (r₁ : PMaps w₁ (K := PUnit) (fun _ => eSec G') (fun _ => eSec G₁) (fun _ => 1) L'.rig L₁.rig e₁)
    (r₂ : PMaps w₂ (K := PUnit) (fun _ => eSec G') (fun _ => eSec G₂) (fun _ => 1) L'.rig L₂.rig e₂)
    (a' : G'.left ⟶ G'.left) (a₁ : G₁.left ⟶ G₁.left) (ha₁ : a' ≫ F₁ = F₁ ≫ a₁) (h0 : eSec G' ≫ a' = eSec G')
    (ψ : Y ⟶ G'.left) (g₀ g₁ : Y ⟶ G₂.left) (hg₀ : ψ ≫ F₂ = g₀) (hg₁ : (ψ ≫ a') ≫ F₂ = g₁)
    (o : (𝟙_ (Over S')).left ⟶ Y) (ho : o ≫ ψ = eSec G') (a b : ℤ)
    (α₀ : LB.Gen (LB.LinComb L₁.L (K := Fin 2) ![𝟙 G₁.left, a₁] ![a, -b])) (hα : α₀.IsGen)
    (hc : LB.Gen.Corr L₁.L _ _ _ _ (LB.pullGen L₁.L _ _ α₀ (eSec G₁))
      (LB.mulGen L₁.L _ _ _ _ (rigPow G₁ L₁.L L₁.rig a) (rigPow G₁ L₁.L L₁.rig (-b)))) :
    ∃ u : LB.Gen (LB.LinComb L₂.L (K := Fin 2) ![g₀, g₁] ![a, -b]), u.IsGen ∧
      (∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over S')).left) (z : Z) (J₂), Good L₂.L z J₂ →
        val u (r ≫ o) z J₂ = val L₂.rig (r ≫ e₂) z J₂ ^ (a - b)) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J₁ J₂ J'), Good L₁.L z J₁ → Good L₂.L z J₂ → Good L'.L z J' →
        val u r z J₂ = val α₀ ((r ≫ ψ) ≫ F₁) z J₁ *
          (ratio w₁ w₂ (r ≫ ψ) z J₁ J₂ J' ^ a * ratio w₁ w₂ ((r ≫ ψ) ≫ a') z J₁ J₂ J' ^ (-b)) := by
  have e₁' : ∀ k, (![ψ, ψ ≫ a'] : Fin 2 → _) k ≫ F₁ = (ψ ≫ F₁) ≫ (![𝟙 G₁.left, a₁] : Fin 2 → _) k := fun k => by
    fin_cases k
    · exact (Category.comp_id _).symm
    · show (ψ ≫ a') ≫ F₁ = (ψ ≫ F₁) ≫ a₁
      rw [Category.assoc, Category.assoc, ha₁]
  have e₂' : ∀ k, (![ψ, ψ ≫ a'] : Fin 2 → _) k ≫ F₂ = (![g₀, g₁] : Fin 2 → _) k := fun k => by
    fin_cases k
    · exact hg₀
    · exact hg₁
  obtain ⟨u, hu, hv⟩ := exists_transport L₁.isLB L₂.isLB L'.isLB hw₁ hw₂ (K := Fin 2) ![ψ, ψ ≫ a'] e₁' e₂' ![a, -b]
    (LB.pullGen L₁.L _ _ α₀ (ψ ≫ F₁)) (pullGen_isGen _ _ _ _ hα _)
  have main : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J₁ J₂ J'), Good L₁.L z J₁ → Good L₂.L z J₂ → Good L'.L z J' →
        val u r z J₂ = val α₀ ((r ≫ ψ) ≫ F₁) z J₁ *
          (ratio w₁ w₂ (r ≫ ψ) z J₁ J₂ J' ^ a * ratio w₁ w₂ ((r ≫ ψ) ≫ a') z J₁ J₂ J' ^ (-b)) := by
    intro Z r z J₁ J₂ J' hJ₁ hJ₂ hJ'
    have f₁ := fun k => (congrArg (r ≫ ·) (e₁' k).symm).trans (Category.assoc _ _ _).symm
    have f₂ := fun k => (congrArg (r ≫ ·) (e₂' k).symm).trans (Category.assoc _ _ _).symm
    have := hv Z r z (fun k => J₁ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₁))
      (fun k => J₂ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₂)) (fun k => J' (r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k))
      (Set.mem_iInter.2 fun k => (congrArg (fun q => q z ∈ L₁.L.U (J₁ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₁))) (f₁ k)).mpr (hJ₁ _))
      (Set.mem_iInter.2 fun k => (congrArg (fun q => q z ∈ L₂.L.U (J₂ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₂))) (f₂ k)).mpr (hJ₂ _)) (hJ'.mem _ r)
    rw [← val_of u r z J₂ _ (fun k => congrArg J₂ (f₂ k)), ← val_of _ r z J₁ _ (fun k => congrArg J₁ (f₁ k)),
      val_pull hJ₁, Fin.prod_univ_two] at this
    rw [Category.assoc r ψ F₁, Category.assoc r ψ a']
    exact this
  refine ⟨u, hu, fun Z r z J₂ hJ₂ => ?_, main⟩
  choose J₁ hJ₁ using fun χ : Z ⟶ G₁.left => exists_chart L₁.isLB (χ z)
  choose J' hJ' using fun χ : Z ⟶ G'.left => exists_chart L'.isLB (χ z)
  have c := val_corr hJ₁ hc (r ≫ e₁)
  rw [val_pull hJ₁, val_mul hJ₁] at c
  have p : ∀ k : ℤ, val (rigPow G₁ L₁.L L₁.rig k) (r ≫ e₁) z J₁ = val L₁.rig (r ≫ e₁) z J₁ ^ k := fun k =>
    map_zpow _ _ _
  rw [main Z _ z J₁ J₂ J' hJ₁ hJ₂ hJ', Category.assoc r o ψ, ho, Category.assoc r _ a', h0, Category.assoc r _ F₁,
    he₁, ← Category.assoc, c, p, p, rig_val he₁ r₁ r z hJ₁ hJ', rig_val he₂ r₂ r z hJ₂ hJ', ratio, sub_eq_add_neg,
    zpow_add, _root_.mul_mul_mul_comm, ← mul_zpow, ← mul_zpow, mul_right_comm, mul_div_cancel]
end GlobalTheory.NormPullExp
