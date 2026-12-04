-- Prove2me | solution 1 for GlobalTheory.SiegelNearby.exists_etale_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:07:55.375353+00:00
-- url     : https://prove2.me/submissions/b31f368b-301b-4813-bb7d-1b36bfd52e08

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricSqrtPrincipalSiegelFiniteEtaleStatement
import Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_2d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyComplexPointEqOfSamePeriodMatrixStatement
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLocalPeriodMatrix
import Definitions.hex_57.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSeparatingPairs
import Definitions.hex_28.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SameCompOfIsHolTo
import Definitions.hex_4e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNhdsSubsetImage
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_b7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicChart
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyNearbyPeriodsSameComponent
import Theorems.hex_a3.hex_32.Thm_GlobalTheory_SiegelNearby_exists_point_lift
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_7c.hex_93.Thm_GlobalTheory_T_exists_symmetric_sqrt_principal_siegel_finite_etale
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.SiegelNearby
open GlobalTheory.ZM.SiegPull GlobalTheory.RigidTranslate
variable {h k : ℕ} {o : Type} [CommRing o] {ζ : o} {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.SiegelNearby
theorem _root_.solution (hL : Out.Laws) {K : Type} [Field K] {ζ : K} (σ : K →+* ℂ) (F : SFam h k ζ) (hk : 2 ≤ k)
    (hζ : IsUnit ζ) (p₀ : Sp ℂ ⟶ F.X) :
    ∃ (R : Type) (_ : CommRing R) (π : Sp R ⟶ F.X) (p : Sp ℂ ⟶ Sp R) (Q : Out.PolAV (Sp R))
      (φ : Q.A.left ⟶ F.univ.A.left), Etale π ∧ p ≫ π = p₀ ∧ SqOf Q F.univ π φ ∧ TorsConst Q.A 2 := by
  have := F.smooth
  have : Smooth F.s := SmoothOfRelativeDimension.smooth (h * (h + 1) / 2) F.s
  have : IsLocallyNoetherian F.X := LocallyOfFiniteType.isLocallyNoetherian F.s
  obtain ⟨U, hU, hp, -⟩ := exists_isAffineOpen_mem_and_subset (X := F.X) (x := p₀ (default : PrimeSpectrum ℂ))
    (U := ⊤) trivial
  have : IsNoetherianRing Γ(F.X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : CharZero K := σ.charZero
  let f : Sp Γ(F.X, U) ⟶ F.X := hU.fromSpec
  have : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  obtain ⟨β, -⟩ := Spec.map_surjective (f ≫ F.s)
  letI : Algebra ℚ Γ(F.X, U) := (β.hom.comp (algebraMap ℚ K)).toAlgebra
  obtain ⟨R, _, _, Q, φ, ⟨h₁, h₂, h₃⟩, hQ, hT⟩ := GlobalTheory.T.exists_symmetric_sqrt_principal_siegel_finite_etale hL h k K ζ Γ(F.X, U) F.X F.s F.univ f hk hζ F.princ
  have : IsFinite (spMap (algebraMap Γ(F.X, U) R)) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 h₁)
  have : Surjective (spMap (algebraMap Γ(F.X, U) R)) := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  have : Etale (spMap (algebraMap Γ(F.X, U) R)) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 h₂)
  have hr : Set.range p₀ ⊆ Set.range f := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum ℂ) z default]
    exact hU.range_fromSpec.ge hp
  obtain ⟨p, hp⟩ := exists_point_lift (spMap (algebraMap Γ(F.X, U) R)) (IsOpenImmersion.lift f p₀ hr)
  exact ⟨R, _, _, p, Q, φ, inferInstance, by rw [← Category.assoc, hp, IsOpenImmersion.lift_fac], hQ, hT⟩
end GlobalTheory.SiegelNearby
