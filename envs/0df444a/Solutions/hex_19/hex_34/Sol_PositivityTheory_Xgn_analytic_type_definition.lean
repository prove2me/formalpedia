-- Prove2me | solution 1 for PositivityTheory.Xgn.analytic_type_definition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:00:07.835487+00:00
-- url     : https://prove2.me/submissions/0fe315dd-386e-4654-99ea-77d3e3bfbfb6

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_01.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFrameOne
import Definitions.hex_85.hex_91.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KahlerFormsOverSubalgebraClosureProperties
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_84.hex_ae.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieMultIffExistsFrame
import Definitions.hex_d5.hex_45.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AnalyticTypeDefinition
import Theorems.hex_c8.hex_72.Thm_PositivityTheory_Xgn_AnalyticTypeDefinition_deriv_transport
import Theorems.hex_0d.hex_d6.Thm_PositivityTheory_Xgn_AnalyticTypeDefinition_cond_transport
import Theorems.hex_66.hex_21.Thm_PositivityTheory_Xgn_AnalyticTypeDefinition_solve
import Theorems.hex_a6.hex_64.Thm_PositivityTheory_Xgn_AnalyticTypeDefinition_level_of_marking
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_99.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Flat_per_det_one
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_15.hex_e1.Thm_GlobalTheory_familyUnif_exp_unique
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (τ τ' : E →+* ℂ) (σ : c.F →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty), IsTypeFn H D.p D.q ty → τ' (H.rt : E) = H.rt0 → (∀ a : 𝓞 E, σ (tauIn c τ a) = τ' (a : E)) → ∀ (e : ∀ i : Fin FU.n, Fin D.p ⊕ Fin D.q → (FU.Di i).La) (ρ : Fin FU.n → ℂ), (∀ i, LinearIndependent (𝓞 E) (e i)) → ∃ Φ : CFn Xo c, ∀ i, IsFlatAn Set.univ τ τ' σ Φ FU i (e i) (ρ i) := by
  intro E _ _ _ H D l Xo c τ τ' σ g ty FU hty hrt hτ e ρ he
  have key : ∀ (y : Sp ℂ ⟶ Xo.XF c) (v : Vecs y D.p) (w : Vecs y D.q), ∃ φ : ℂ, ∀ i P V W C Fm B,
      IsPeriod (FU.Di i) ty P → under y = FU.u i P → IsFramed Set.univ τ σ y v w →
      (∀ a, IsDerivAt0 (fun z => (FU.ex i P z).left) (V a) (v a).left) →
      (∀ j, IsDerivAt0 (fun z => (FU.ex i P z).left) (W j) (w j).left) →
      PositivityTheory.Xgn.AnalyticTypeDefinition.Cond (FU.Di i) ty τ' (e i) P V W C Fm B → φ * (Matrix.fromRows C Fm).det = ρ i := by
    intro y v w
    by_cases hex : ∃ i P, IsPeriod (FU.Di i) ty P ∧ under y = FU.u i P ∧ IsFramed Set.univ τ σ y v w
    · obtain ⟨i₀, P₀, hP₀, hy₀, hfr⟩ := hex
      obtain ⟨d, hd0, hd⟩ := PositivityTheory.Xgn.AnalyticTypeDefinition.solve D l Xo c τ τ' σ g ty FU hty hrt hτ i₀ (e i₀) P₀ y v w
        (he i₀) hP₀ hy₀ hfr
      refine ⟨ρ i₀ / d, fun i P V W C Fm B hP hy _ a1 a2 a3 => ?_⟩
      obtain rfl : i = i₀ := FU.disj i i₀ P P₀ hP hP₀ (hy.symm.trans hy₀)
      obtain ⟨h, gam, b1, b2, b3, b4, -⟩ :=
        GlobalTheory.familyUnif_exp_unique E H D l Xo _ g ty FU i i P P₀ hP hP₀ (hy.symm.trans hy₀)
      have hdet := per_det_one E H (FU.Di i) l gam b3 (PositivityTheory.Xgn.AnalyticTypeDefinition.level_of_marking FU i gam b4)
      obtain ⟨C', Fm', B', k1, k2⟩ := PositivityTheory.Xgn.AnalyticTypeDefinition.cond_transport (FU.Di i) ty τ' (e i) (he i)
        (by rw [(FU.sig i).1, (FU.sig i).2]) P P₀ hP hP₀ h.toLinearMap gam.toLinearMap b2 b3 hdet V W C Fm B a3
      rw [← k2, hd _ _ C' Fm' B'
        (fun a => PositivityTheory.Xgn.AnalyticTypeDefinition.deriv_transport _ _ h b1 _ _ (a1 a))
        (fun j => PositivityTheory.Xgn.AnalyticTypeDefinition.deriv_transport _ _ h b1 _ _ (a2 j)) k1]
      exact div_mul_cancel₀ _ hd0
    · exact ⟨0, fun i P V W C Fm B hP hy hfr _ _ _ => absurd ⟨i, P, hP, hy, hfr⟩ hex⟩
  choose Φ hΦ using key
  exact ⟨Φ, fun i P y v w V W C Fm B h1 h2 h3 h4 h5 h6 h7 h8 => hΦ y v w i P V W C Fm B h1 h2 h3 h4 h5 ⟨h6, h7, h8⟩⟩
end PositivityTheory.Xgn
