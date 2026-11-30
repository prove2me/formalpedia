-- Prove2me | solution 1 for PositivityTheory.Xgn.integral_model_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:05:54.239589+00:00
-- url     : https://prove2.me/submissions/2fd81a44-5d16-49dc-bc9b-bf8a5d1dfff1

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_65.hex_0a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IntegralModelFacts
import Theorems.hex_33.hex_19.Thm_PositivityTheory_Xgn_IntegralModelFacts_mem_range_spMap
import Theorems.hex_61.hex_95.Thm_PositivityTheory_Xgn_IntegralModelFacts_lieMult_pt
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_29.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_finrank_eigSp_of_lieMult
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_genMap_fromSpecStalk
import Theorems.hex_4a.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_iff_of_isCptGen
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_31.hex_ed.Thm_PositivityTheory_HtPt_Htat_lie_fin
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_j_s
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace PositivityTheory.Xgn.IntegralModelFacts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
end PositivityTheory.Xgn.IntegralModelFacts
private theorem normalCpt_of_isNormalScheme_isCptGen {X : Scheme} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (hX : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X) (hg : GlobalTheory.CompanionTheory.Ar.IsCptGen ξ) :
    GlobalTheory.CompanionTheory.Ar.Flat.NormalCpt ξ := by
  intro p a ha
  obtain ⟨hdom, hic⟩ := hX p.1
  have hinj : Function.Injective (GlobalTheory.CompanionTheory.Ar.genMap ξ p) := hg.inj p
  have hfrac : ∀ z : Ω, ∃ r t : X.presheaf.stalk p.1, GlobalTheory.CompanionTheory.Ar.genMap ξ p t ≠ 0 ∧
      z * GlobalTheory.CompanionTheory.Ar.genMap ξ p t = GlobalTheory.CompanionTheory.Ar.genMap ξ p r := by
    intro z
    obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (x := p.1) (U := ⊤) trivial
    have hgU : GlobalTheory.CompanionTheory.Ar.genPt ξ ∈ U := p.2.mem_open U.2 hpU
    letI : Algebra Γ(X, U) (X.presheaf.stalk (GlobalTheory.CompanionTheory.Ar.genPt ξ)) :=
      (X.presheaf.germ U _ hgU).hom.toAlgebra
    haveI := hU.isLocalization_stalk ⟨_, hgU⟩
    have hφ : ∀ u, GlobalTheory.CompanionTheory.Ar.genMap ξ p (X.presheaf.germ U p.1 hpU u) =
        (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ U _ hgU u) := by
      intro u
      show (X.presheaf.germ U p.1 hpU ≫ X.presheaf.stalkSpecializes p.2 ≫
        Scheme.stalkClosedPointTo ξ).hom u = _
      rw [← TopCat.Presheaf.germ_stalkSpecializes X.presheaf hpU p.2]
      rfl
    obtain ⟨s, hs⟩ : ∃ s : X.presheaf.stalk (GlobalTheory.CompanionTheory.Ar.genPt ξ),
        (Scheme.stalkClosedPointTo ξ).hom s = z := hg.bij.2 z
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj (S := X.presheaf.stalk (GlobalTheory.CompanionTheory.Ar.genPt ξ))
      (hU.primeIdealOf ⟨_, hgU⟩).asIdeal.primeCompl s
    refine ⟨X.presheaf.germ U p.1 hpU r, X.presheaf.germ U p.1 hpU t, ?_, ?_⟩
    · rw [hφ]
      have hu : IsUnit (X.presheaf.germ U _ hgU (t : Γ(X, U))) :=
        IsLocalization.map_units (X.presheaf.stalk (GlobalTheory.CompanionTheory.Ar.genPt ξ)) t
      exact (hu.map (Scheme.stalkClosedPointTo ξ).hom).ne_zero
    · rw [hφ, hφ, ← hs]
      exact (map_mul (Scheme.stalkClosedPointTo ξ).hom _ _).symm.trans
        (congrArg (Scheme.stalkClosedPointTo ξ).hom hrt)
  letI : Algebra (X.presheaf.stalk p.1) Ω := (GlobalTheory.CompanionTheory.Ar.genMap ξ p).toAlgebra
  haveI : IsFractionRing (X.presheaf.stalk p.1) Ω := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ (fun h => nonZeroDivisors.ne_zero hy (hinj (by
        rw [map_zero]; exact h)))
    · intro z
      obtain ⟨r, t, ht, hz⟩ := hfrac z
      exact ⟨⟨r, ⟨t, mem_nonZeroDivisors_of_ne_zero (fun h => ht (by rw [h, map_zero]))⟩⟩, hz⟩
    · intro x y hxy
      exact ⟨1, by rw [hinj hxy]⟩
  obtain ⟨P, hPm, hP⟩ := ha
  let e : X.presheaf.stalk p.1 ≃+* GlobalTheory.CompanionTheory.Ar.regAt ξ p :=
    RingEquiv.ofBijective (GlobalTheory.CompanionTheory.Ar.genMap ξ p).rangeRestrict
      ⟨fun x y h => hinj (congrArg Subtype.val h), (GlobalTheory.CompanionTheory.Ar.genMap ξ p).rangeRestrict_surjective⟩
  have hcomp : (algebraMap (X.presheaf.stalk p.1) Ω).comp e.symm.toRingHom =
      algebraMap (GlobalTheory.CompanionTheory.Ar.regAt ξ p) Ω := by
    ext u
    change GlobalTheory.CompanionTheory.Ar.genMap ξ p (e.symm u) = (u : Ω)
    conv_rhs => rw [← e.apply_symm_apply u]
    rfl
  have hint : IsIntegral (X.presheaf.stalk p.1) a := by
    refine ⟨P.map e.symm.toRingHom, hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact hP
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨y, hy⟩
private theorem mem_range_pullback_fst_iff_unitAt {X : Scheme} {Ω O F : Type} [Field Ω] [CommRing O] [Field F]
    (ξ : Spec (CommRingCat.of Ω) ⟶ X) (s : X ⟶ ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp O) (β : O →+* F)
    (hβ : Function.Injective β) (k : F →+* Ω) (hg : GlobalTheory.CompanionTheory.Ar.IsCptGen ξ)
    (hs : ξ ≫ s = ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap (k.comp β)) (x : GlobalTheory.CompanionTheory.Ar.Cpt ξ) :
    x.1 ∈ Set.range (pullback.fst s (ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap β)) ↔
      ∀ o : O, o ≠ 0 → GlobalTheory.CompanionTheory.Ar.unitAt ξ x (k (β o)) := by
  rw [Scheme.Pullback.range_fst, Set.mem_preimage,
    PositivityTheory.Xgn.IntegralModelFacts.mem_range_spMap β hβ]
  obtain ⟨θ, hθs⟩ := Spec.map_surjective (X.fromSpecStalk x.1 ≫ s)
  have hgen : ∀ o, GlobalTheory.CompanionTheory.Ar.genMap ξ x (θ.hom o) = k (β o) := by
    have e1 := GlobalTheory.CompanionTheory.Ar.LieCarrier.genMap_fromSpecStalk x
    have h1 : Spec.map (θ ≫ CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.genMap ξ x)) =
        Spec.map (CommRingCat.ofHom (k.comp β)) :=
      (Spec.map_comp _ _).trans ((congrArg (Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.genMap ξ x)) ≫ ·) hθs).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) e1).trans hs)))
    have h2 := Spec.map_injective h1
    intro o
    exact congrArg (fun f => f.hom o) h2
  have hcp := congrArg (fun f : Spec (X.presheaf.stalk x.1) ⟶ ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp O =>
    f (IsLocalRing.closedPoint (X.presheaf.stalk x.1))) hθs
  have hpt : s x.1 = Spec.map θ (IsLocalRing.closedPoint (X.presheaf.stalk x.1)) :=
    (congrArg s (Scheme.fromSpecStalk_closedPoint (X := X) (x := x.1))).symm.trans hcp.symm
  have hmem : (s x.1).asIdeal = Ideal.comap θ.hom (IsLocalRing.maximalIdeal (X.presheaf.stalk x.1)) :=
    congrArg PrimeSpectrum.asIdeal hpt
  refine forall_congr' fun o => imp_congr_right fun _ => ?_
  refine Iff.trans ?_ (GlobalTheory.CompanionTheory.Ar.unitAt_iff_of_isCptGen ξ hg x _).symm
  rw [hmem, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  constructor
  · intro hu
    exact ⟨θ.hom o, hu, hgen o⟩
  · rintro ⟨u, hu, hu'⟩
    rw [← hgen o] at hu'
    rwa [← hg.inj x hu']
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory.Xgn.IntegralModelFacts
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O] (β : O →+* c.F) (Y : Model Xo c β) (U : Set (Xo.XF c)) (Z : CptOver Y U) (τ : E →+* ℂ), Function.Injective β → (∀ x : c.F, ∃ a b : O, b ≠ 0 ∧ x * β b = β a) → τ (H.rt : E) = H.rt0 → IsProper Y.s ∧ NormalCpt (Z.ξ₀ ≫ Y.j) ∧ (Z.ξ₀ ≫ Y.j) ≫ Y.s = spMap (Z.inc.comp β) ∧ (∀ x, x ∈ Z.genFib ↔ ∀ o : O, o ≠ 0 → unitAt (Z.ξ₀ ≫ Y.j) x (Z.inc (β o))) ∧ FiniteDimensional Z.Ω Z.V ∧ Module.finrank Z.Ω (eigSp Z.ρ (Z.inc.comp (tauIn c τ))) = D.p ∧ Module.finrank Z.Ω (eigSp Z.ρ (Z.inc.comp (tauIn c (ComplexEmbedding.conjugate τ)))) = D.q := by
  intro E _ _ _ H D l Xo c O _ _ _ β Y U Z τ hβ hfrac hτ
  haveI := Y.t.semi.smooth
  have hlie := PositivityTheory.Xgn.IntegralModelFacts.lieMult_pt Y τ hτ Z.inc Z.ξ₀ Z.over_inc
  have hs : (Z.ξ₀ ≫ Y.j) ≫ Y.s = spMap (Z.inc.comp β) := by
    rw [Category.assoc, ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model.j_s, ← Category.assoc, Z.over_inc]
    simp only [spMap, ← Spec.map_comp]
    rfl
  refine ⟨ReciprocityTheory.ChartRestriction.G.Geo.Tor.projProper O Y.X Y.s Y.proj, normalCpt_of_isNormalScheme_isCptGen _ Y.normal Z.gen, hs,
    fun x => mem_range_pullback_fst_iff_unitAt _ Y.s β hβ Z.inc Z.gen hs x,
    (PositivityTheory.HtPt.Htat.lie_fin _ _ _ _ _ Z.M).1, ?_, ?_⟩
  · exact GlobalTheory.CompanionTheory.Ar.EigRank.finrank_eigSp_of_lieMult _ _ _ _ _ _ _ _ _ Z.M Z.ρ Z.act hlie.1
  · exact GlobalTheory.CompanionTheory.Ar.EigRank.finrank_eigSp_of_lieMult _ _ _ _ _ _ _ _ _ Z.M Z.ρ Z.act hlie.2
end PositivityTheory.Xgn
