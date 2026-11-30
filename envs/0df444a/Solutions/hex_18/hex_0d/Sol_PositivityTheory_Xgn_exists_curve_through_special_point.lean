-- Prove2me | solution 1 for PositivityTheory.Xgn.exists_curve_through_special_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:49:54.184775+00:00
-- url     : https://prove2.me/submissions/cbfa43b7-bd37-4df1-8075-5431779e5b97

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_b4.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueValuationRingLift
import Definitions.hex_1d.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPrimeDimOneAvoiding
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsCurveThroughSpecialPoint
import Theorems.hex_bd.hex_ea.Thm_PositivityTheory_Xgn_CurveExistence_alg
import Theorems.hex_d8.hex_4d.Thm_PositivityTheory_Xgn_CurveExistence_chart
import Theorems.hex_f3.hex_b5.Thm_PositivityTheory_Xgn_CurveExistence_val_stalk
import Theorems.hex_42.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_unitAt_iff
import Theorems.hex_2d.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_genMap_specializes
import Theorems.hex_93.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Flat_existsUnique_valuationRing_lift
import Theorems.hex_bd.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_curve_of_function_field
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_chart
import Theorems.hex_1d.hex_cc.Thm_GroundTheory_Arith_Toric_IsRationalPolyhedral_fg
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_65.hex_74.Thm_PositivityTheory_Xgn_exists_prime_dim_one_avoiding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open IsLocalRing PositivityTheory.Xgn.CurveExistence
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O)) [IsProper s] (ϖ : O), Irreducible ϖ → Function.Injective (algebraMap O Ω) → ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) → IsCptGen ξ → ∀ (y x : Cpt ξ) (g : Ω), ¬ unitAt ξ y (algebraMap O Ω ϖ) → y.1 ⤳ x.1 → IsClosed ({x.1} : Set X) → g ∈ regAt ξ x → unitAt ξ y g → ¬ unitAt ξ x g → ∃ (Γ : FibreCurve ξ (algebraMap O Ω ϖ)) (i : Γ.C.I), y.1 ⤳ centre Γ.η ∧ unitAt ξ ⟨centre Γ.η, Γ.η_spec⟩ g ∧ centre (Γ.z i) = x.1 := by
  intro X Ω _ ξ O _ _ _ _ s _ ϖ hϖ _ hs hξ y x g hy hyx hx hg hgy hgx
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨β, hβ, hfun⟩ := chart s x.1 hx
  obtain ⟨γ, rfl⟩ := hg
  have hξx : Spec.map (CommRingCat.ofHom (genMap ξ x)) ≫ X.fromSpecStalk x.1 = ξ := by
    exact (congrArg (· ≫ X.fromSpecStalk x.1)
      (Spec.map_comp (X.presheaf.stalkSpecializes x.2) (Scheme.stalkClosedPointTo ξ))).trans
      ((Category.assoc _ _ _).trans ((congrArg (Spec.map (Scheme.stalkClosedPointTo ξ) ≫ ·)
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk x.2)).trans (Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ)))
  have hcomp : ∀ {R : Type} [CommRing R] (φ : X.presheaf.stalk x.1 →+* R),
      (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x.1) ≫ s = Spec.map (CommRingCat.ofHom (φ.comp β)) := by
    intro R _ φ
    rw [Category.assoc, hβ, ← Spec.map_comp]
    rfl
  have hβo : ∀ o, genMap ξ x (β o) = algebraMap O Ω o := fun o => by
    have e := hcomp (genMap ξ x)
    rw [hξx, hs] at e
    exact (congrArg (fun f => f.hom o) (Spec.map_injective e)).symm
  let ρ : X.presheaf.stalk x.1 →+* X.presheaf.stalk y.1 := (X.presheaf.stalkSpecializes hyx).hom
  let q : Ideal (X.presheaf.stalk x.1) := (maximalIdeal _).comap ρ
  haveI hq : q.IsPrime := Ideal.comap_isPrime _ _
  have hqm : ∀ σ, σ ∉ q ↔ unitAt ξ y (genMap ξ x σ) := fun σ => by
    have e0 : genMap ξ y (ρ σ) = genMap ξ x σ := ProjectiveLinePlaces.genMap_specializes hyx y.2 x.2 σ
    rw [← e0, CptModel.unitAt_iff]
    change ¬ (ρ σ ∈ maximalIdeal _) ↔ _
    rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨t, ht, e⟩ => hξ.inj y e ▸ ht⟩
  have hγq : γ ∉ q := (hqm γ).2 hgy
  have hγu : ¬ IsUnit γ := fun h => hgx ((CptModel.unitAt_iff ξ x _).2 ⟨γ, h, rfl⟩)
  have hϖq : β ϖ ∈ q := by
    by_contra h
    exact hy (hβo ϖ ▸ (hqm _).1 h)
  haveI : IsLocalRing (X.presheaf.stalk x.1 ⧸ q) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk q) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hγ0 : Ideal.Quotient.mk q γ ≠ 0 := fun h => hγq (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨P, hP, hγP, hd⟩ := PositivityTheory.Xgn.exists_prime_dim_one_avoiding (X.presheaf.stalk x.1 ⧸ q) (Ideal.Quotient.mk q γ) hγ0
    fun hF => by
      obtain ⟨b, hb⟩ := hF.mul_inv_cancel hγ0
      exact hγu (IsLocalHom.map_nonunit γ (IsUnit.of_mul_eq_one b hb))
  let D := (X.presheaf.stalk x.1 ⧸ q) ⧸ P
  let π : X.presheaf.stalk x.1 →+* D := (Ideal.Quotient.mk P).comp (Ideal.Quotient.mk q)
  have hπq : ∀ σ ∈ q, π σ = 0 := fun σ h => by
    change Ideal.Quotient.mk P (Ideal.Quotient.mk q σ) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
  obtain ⟨alg, halg, hfg, htr⟩ := hfun D π (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective) hd
    fun o ho => by
      rw [hϖ.maximalIdeal_eq] at ho
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ho
      rw [map_mul, map_mul, hπq _ hϖq, mul_zero]
  let φ : X.presheaf.stalk x.1 →+* FractionRing D := (algebraMap D (FractionRing D)).comp π
  have hφγ : φ γ ≠ 0 := fun h => hγP (Ideal.Quotient.eq_zero_iff_mem.1
    ((map_eq_zero_iff _ (IsFractionRing.injective D (FractionRing D))).1 h))
  have hφq : ∀ σ ∈ q, φ σ = 0 := fun σ h => by
    change algebraMap D _ (π σ) = 0
    rw [hπq σ h, map_zero]
  let η : Spec (CommRingCat.of (FractionRing D)) ⟶ X := Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x.1
  have hyη : y.1 ⤳ centre η := by
    have e1 : y.1 = X.fromSpecStalk x.1 (⟨q, hq⟩ : PrimeSpectrum _) := by
      have := congrArg (fun f => f (closedPoint (X.presheaf.stalk y.1)))
        (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hyx)
      exact (Scheme.fromSpecStalk_closedPoint.symm.trans this.symm :)
    have e2 : (⟨q, hq⟩ : PrimeSpectrum _) ⤳ PrimeSpectrum.comap φ (closedPoint _) :=
      (PrimeSpectrum.le_iff_specializes _ _).1 fun σ h => by
        change φ σ ∈ maximalIdeal _
        rw [hφq σ h]
        exact zero_mem _
    rw [e1]
    exact e2.map (X.fromSpecStalk x.1).continuous
  have hη : genPt ξ ⤳ centre η := y.2.trans hyη
  obtain ⟨C, hw, htriv, -, hall⟩ := exists_curve_of_function_field _ _ hfg htr
  have hk : ∀ i (a : ResidueField O), algebraMap _ (FractionRing D) a ∈ (C.v i).valuationSubring := fun i a => by
    change C.v i _ ≤ 1
    by_cases h : a = 0
    · simp [h]
    · exact (htriv i a h).le
  let b : ∀ i, O →+* (C.v i).valuationSubring := fun i =>
    (φ.comp β).codRestrict _ fun o => (halg o) ▸ hk i (residue O o)
  have hz := fun i => existsUnique_valuationRing_lift O (C.v i).valuationSubring (FractionRing D) (b i) X s η
    (hcomp φ)
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing φ
  obtain ⟨i, rfl, -⟩ := hall W (by
      rintro rfl
      refine hγu (hloc.map_nonunit γ (IsUnit.of_mul_eq_one ⟨(φ γ)⁻¹, trivial⟩ (Subtype.ext ?_)))
      exact mul_inv_cancel₀ hφγ)
    fun a => by
      obtain ⟨o, rfl⟩ := residue_surjective a
      rw [halg]
      exact hW (β o)
  let φ' : X.presheaf.stalk x.1 →+* (C.v i).valuationSubring := φ.codRestrict _ hW
  haveI : IsLocalHom φ' := hloc
  have hzi : Spec.map (CommRingCat.ofHom φ') ≫ X.fromSpecStalk x.1 = (hz i).choose :=
    (hz i).choose_spec.2 _ ⟨by
      rw [← Category.assoc, ← Spec.map_comp]
      rfl, hcomp φ'⟩
  have h0 : ValAt ξ η (algebraMap O Ω ϖ) 0 := by
    have := (val_stalk hξ x φ hη (β ϖ)).1
    rwa [hβo, hφq _ hϖq] at this
  refine ⟨{ k := ResidueField O, κ := FractionRing D, fg := hfg, trdeg := htr, C := C, w_pos := hw, triv := htriv,
            all := hall, η := η, η_spec := hη, η_zero := h0, z := fun j => (hz j).choose,
            z_gen := fun j => (hz j).choose_spec.1.1 }, i, hyη,
    (val_stalk hξ x φ hη γ).2 (IsUnit.mk0 _ hφγ), ?_⟩
  change centre (hz i).choose = x.1
  rw [← hzi]
  change X.fromSpecStalk x.1 (PrimeSpectrum.comap φ' (closedPoint _)) = x.1
  rw [comap_closedPoint]
  exact Scheme.fromSpecStalk_closedPoint
end PositivityTheory.Xgn
