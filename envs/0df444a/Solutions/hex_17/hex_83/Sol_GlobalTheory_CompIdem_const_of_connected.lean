-- Prove2me | solution 1 for GlobalTheory.CompIdem.const_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:33:38.924227+00:00
-- url     : https://prove2.me/submissions/f48cc247-8a4a-44ce-aa7e-c080cbebfe25

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_04.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralRatZetaOfCoeff
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfRatPoint
import Definitions.hex_7a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueEqUnitSmoothConnectedBase
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Theorems.hex_d5.hex_47.Thm_GlobalTheory_CompIdem_exists_factor
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_85.hex_42.Thm_GlobalTheory_DivisibleHom_exists_factor
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_a8.hex_cb.Thm_GlobalTheory_EndDivisible_exists_factor
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d4.hex_2e.Thm_GlobalTheory_IsNormalScheme_isIntegral_of_connectedSpace
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e4.hex_f0.Thm_GlobalTheory_KeyFam_isPreirreducible_connectedComponent_of_smooth
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_LocLift_isHolTo_comp_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_fc.hex_28.Thm_GlobalTheory_RootConst_continuous_of_holomorphic_families
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_RootConst_preconnectedSpace_algHom
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_48.hex_f4.Thm_GlobalTheory_ThetaValueCont_isHolTo_spMap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.CompIdem
open GlobalTheory.AffinePoints
namespace GlobalTheory.CompIdem
theorem _root_.solution {Z : Scheme.{0}} (g : Z ⟶ Sp ℂ) [Smooth g] [ConnectedSpace Z]
    (t : (Sp ℂ ⟶ Z) → ℕ)
    (ht : ∀ (m : ℕ) (B : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ Z)), IsOpen B →
      (∀ b ∈ B, y b ≫ g = 𝟙 _) → IsHolTo B y → ContinuousOn (fun b => t (y b)) B)
    (p q : Sp ℂ ⟶ Z) (hp : p ≫ g = 𝟙 _) (hq : q ≫ g = 𝟙 _) : t p = t q := by
  have hirr : IrreducibleSpace Z := by
    obtain ⟨z⟩ : Nonempty Z := inferInstance
    have := GlobalTheory.KeyFam.isPreirreducible_connectedComponent_of_smooth g z
    rw [PreconnectedSpace.connectedComponent_eq_univ] at this
    exact { isPreirreducible_univ := this, toNonempty := ⟨z⟩ }
  have hK : GlobalTheory.IsNormalScheme (Spec (.of ℂ)) := inferInstance
  have : GlobalTheory.IsNormalScheme Z := (GlobalTheory.isNormalScheme_iff Z).mpr
    (forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth g ((GlobalTheory.isNormalScheme_iff _).mp hK))
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsIntegral Z := GlobalTheory.IsNormalScheme.isIntegral_of_connectedSpace Z
  have key : ∀ (R : CommRingCat.{0}) (i : Spec R ⟶ Z) [IsOpenImmersion i] (p q : Sp ℂ ⟶ Z),
      p ≫ g = 𝟙 _ → q ≫ g = 𝟙 _ → p (IsLocalRing.closedPoint ℂ) ∈ Set.range i →
      q (IsLocalRing.closedPoint ℂ) ∈ Set.range i → t p = t q := by
    intro R i _ p q hp hq hpi hqi
    have : Nonempty (Spec R) := ⟨hpi.choose⟩
    have : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion i
    have : IsDomain R := (affine_isIntegral_iff R).1 this
    let c : CommRingCat.of ℂ ⟶ R := Spec.preimage (i ≫ g)
    have hc : Spec.map c = i ≫ g := Spec.map_preimage _
    have hsm : Smooth (Spec.map c) := by rw [hc]; infer_instance
    letI : Algebra ℂ R := c.hom.toAlgebra
    have : Algebra.Smooth ℂ R := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 hsm
    have halg : ∀ φ : R →+* ℂ, (spMap φ ≫ i) ≫ g = 𝟙 _ ↔ ∀ a, φ (algebraMap ℂ R a) = a := by
      intro φ
      rw [Category.assoc, ← hc]
      show Spec.map (CommRingCat.ofHom φ) ≫ Spec.map c = 𝟙 _ ↔ _
      rw [← Spec.map_comp, ← Spec.map_id, Spec.map_injective.eq_iff]
      constructor
      · intro h a
        exact congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => f.hom a) h
      · intro h
        ext a
        exact h a
    obtain ⟨φ, rfl⟩ := exists_factor i p hpi
    obtain ⟨ψ, rfl⟩ := exists_factor i q hqi
    have := GlobalTheory.RootConst.preconnectedSpace_algHom R
    have hcont := GlobalTheory.RootConst.continuous_of_holomorphic_families R
      (fun s => (t (spMap s.toRingHom ≫ i) : ℂ)) (fun m B s hB hs => by
        have h1 := ht m B (fun b => spMap (s b).toRingHom ≫ i) hB
          (fun b _ => (halg _).2 fun a => (s b).commutes a)
          (GlobalTheory.LocLift.isHolTo_comp_hom (GlobalTheory.ThetaValueCont.isHolTo_spMap hB (fun b => (s b).toRingHom) hs) i)
        exact (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℂ))).comp_continuousOn h1)
    have hdisc : IsDiscrete (Set.range fun n : ℕ => (n : ℂ)) :=
      by
        have h0 : Topology.IsEmbedding (fun n : ℕ => (n : ℂ)) := by
          have h := Complex.isometry_ofReal.isEmbedding.comp Nat.isClosedEmbedding_coe_real.isEmbedding
          exact h
        exact h0.isDiscrete_range
    have := isPreconnected_univ.constant_of_mapsTo hdisc hcont.continuousOn (fun s _ => ⟨_, rfl⟩)
      (x := { φ with commutes' := (halg φ).1 hp }) (y := { ψ with commutes' := (halg ψ).1 hq }) trivial trivial
    exact_mod_cast this
  obtain ⟨R, i, _, hi, -⟩ := Z.exists_affine_mem_range_and_range_subset
    (x := p (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  obtain ⟨R', i', _, hi', -⟩ := Z.exists_affine_mem_range_and_range_subset
    (x := q (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  have := LocallyOfFiniteType.jacobsonSpace g
  have ho := i.isOpenEmbedding.isOpen_range
  have ho' := i'.isOpenEmbedding.isOpen_range
  have hne : (Set.range i ∩ Set.range i').Nonempty := nonempty_preirreducible_inter ho ho' ⟨_, hi⟩ ⟨_, hi'⟩
  obtain ⟨x, ⟨h1, h2⟩, hx⟩ := nonempty_inter_closedPoints hne (ho.inter ho').isLocallyClosed
  have hr := pointOfClosedPoint_comp g x hx
  have hra := pointOfClosedPoint_apply g x hx (IsLocalRing.closedPoint ℂ)
  exact (key R i p _ hp hr hi (by rw [hra]; exact h1)).trans (key R' i' _ q hr hq (by rw [hra]; exact h2) hi')
end GlobalTheory.CompIdem
