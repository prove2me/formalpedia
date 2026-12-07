-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.TorusUnif.torus_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:48.754195+00:00
-- url     : https://prove2.me/submissions/97648a42-4d29-48a0-952d-c991eebdd6c1

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_00.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLift
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
import Definitions.hex_38.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianFiniteCoverTorusStatement
import Definitions.hex_18.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusInjectiveOnOpenStatement
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_7f.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsFiniteTypeOverIntegersStatement
import Definitions.hex_d2.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AnalyticPointsFiniteCompactStatement
import Definitions.hex_18.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFinitePullbackStatement
import Definitions.hex_24.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricTorusPullbackStatement
import Definitions.hex_f8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteSurjectiveLiftsPointsStatement
import Definitions.hex_94.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IrreducibleClosedIntegralSubschemeStatement
import Definitions.hex_84.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusSplitPullbackGenericStatement
import Definitions.hex_1e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianSquareNormGramStatement
import Definitions.hex_e3.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianLieMetricHeight
import Theorems.hex_83.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_noeth_good
import Theorems.hex_95.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_xq_facts
import Theorems.hex_ff.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_stratum_good
import Theorems.hex_c8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_goodAt_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_2e.hex_fa.Thm_GlobalTheory_T_coords_finite_type_over_integers
import Theorems.hex_a4.hex_f0.Thm_GlobalTheory_T_irreducible_closed_integral_subscheme
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompanionTheory.Ar.TorusUnif
theorem _root_.solution : GlobalTheory.Published.SemiAbelianHomExtension → ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (ξ : Sp Ω ⟶ X), CharZero Ω → (∀ q : X, genPt ξ ⤳ q) → CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ (G : Over X) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (h : LieMetric M y), ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : Type) [Field L] [NumberField L] (z : Sp (𝓞 L) ⟶ X) (GK : Over (Sp L)) [GrpObj GK] (φ : GK.left ⟶ G.left) (τ : TorusExtension GK), letI := τ.addCommGroup; IsGrpPullback GK G (spMap (algebraMap (𝓞 L) L) ≫ z) φ → ∃ (r : ℕ) (bs : Module.Basis (Fin r) ℤ (τ.X →+ ℤ)), ∀ (MT : LieModel (splitTorus (Sp L) τ.X) (𝟙 _) (τ.X →+ L)), IsCocharLie MT → ∀ (B : GroundTheory.Heights₂.Heights.HermitianBundle.{0} L) (MB : LieModel G z B.carrier), IsFibre (fun z v w c => c = h.ip z v w) z B MB → ∀ ε : Fin r → B.carrier, (∀ a, MB.Lifts (algebraMap (𝓞 L) L) φ (ε a) (MT.pt ((Int.castAddHom L).comp (bs a)) ≫ τ.i)) → ∀ (σ : L →+* ℂ) (w : Fin r → ℂ), C⁻¹ * ∑ a, ‖w a‖ ^ 2 ≤ sqAt B σ (∑ a, GroundTheory.Heights₂.Heights.ComplexAt.ofComplex σ (w a) ⊗ₜ[𝓞 L] ε a) ∧ sqAt B σ (∑ a, GroundTheory.Heights₂.Heights.ComplexAt.ofComplex σ (w a) ⊗ₜ[𝓞 L] ε a) ≤ C * ∑ a, ‖w a‖ ^ 2 := by
  intro hFC X Ω _ K _ J _ y ξ hc hall hT G _ _ hG Li _ _ M h
  obtain ⟨hq1, hq2, hq3, hq4⟩ := xq_facts X (GlobalTheory.T.coords_finite_type_over_integers X Ω K J y ξ hall hT)
  let Good : ℝ → XQ X → Prop := fun C t => 1 ≤ C ∧ ∀ (L : Type) [Field L] [NumberField L] (z : Sp (𝓞 L) ⟶ X)
      (GK : Over (Sp L)) [GrpObj GK] (φ : GK.left ⟶ G.left) (τ : TorusExtension GK),
      IsGrpPullback GK G (spMap (algebraMap (𝓞 L) L) ≫ z) φ →
      toXQ (spMap (algebraMap (𝓞 L) L) ≫ z) (IsLocalRing.closedPoint L) = t → GoodAt h C z φ τ
  have key := noeth_good (T := XQ X) Good (fun C C' t hCC hg => ⟨hg.1.trans hCC, fun L _ _ z GK _ φ τ hP ht =>
    goodAt_mono h hg.1 hCC (hg.2 L z GK φ τ hP ht)⟩) ?_
  · obtain ⟨C, hC, hg⟩ := key
    exact ⟨C, hC, fun L _ _ z GK _ φ τ hP => (hg _).2 L z GK φ τ hP rfl⟩
  · intro F hF hFi
    obtain ⟨Z, hZ, i, hi, hr, hlift⟩ := GlobalTheory.T.irreducible_closed_integral_subscheme (XQ X) F hF hFi
    obtain ⟨U, C, hU, hC, hgood⟩ := stratum_good hFC X Ω K J y ξ hall hT G hG Li M h Z i hi
    refine ⟨i '' (U : Set Z)ᶜ, hi.base_closed.isClosedMap _ U.isOpen.isClosed_compl, ?_, C, hC, fun t ht hnt => ?_⟩
    · have hsub : i '' (U : Set Z)ᶜ ⊆ F := by
        rintro _ ⟨p, -, rfl⟩
        exact hr ▸ Set.mem_range_self p
      refine ⟨hsub, fun hne => ?_⟩
      obtain ⟨p, hp⟩ := hU
      have hpF : i p ∈ F := hr ▸ Set.mem_range_self p
      obtain ⟨q, hq, hqp⟩ := hne hpF
      exact hq (hi.base_closed.injective hqp ▸ hp)
    · refine ⟨hC, fun L _ _ z GK _ φ τ hP ht' => ?_⟩
      obtain ⟨x', hx'⟩ := hlift L (toXQ (spMap (algebraMap (𝓞 L) L) ≫ z)) (ht' ▸ ht)
      refine hgood L z GK φ τ hP x' hx' ?_
      intro p _
      have hpc : p = IsLocalRing.closedPoint L := Subsingleton.elim _ _
      subst hpc
      by_contra hn
      refine hnt ⟨x' (IsLocalRing.closedPoint L), hn, ?_⟩
      rw [← ht', ← hx']
      rfl
end GlobalTheory.CompanionTheory.Ar.TorusUnif
