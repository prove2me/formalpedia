-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtLink.stalk_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:30:29.469239+00:00
-- url     : https://prove2.me/submissions/2e46dc8c-556b-4986-bc55-ee4610272819

import Mathlib
import Definitions.hex_89.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilOpenChart
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_51.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkLoc
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_65.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_dual_comp
import Theorems.hex_12.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_snd_epsMul
import Theorems.hex_5a.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_hk_stalk
import Theorems.hex_33.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_spec_comp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_b6.hex_8b.Thm_PositivityTheory_HtPt_Htat_QuotientDualMap_snd_epsMul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtLink
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.BT hiding genPt
open GlobalTheory.CompanionTheory.Ar.HTTie
open GlobalTheory.CompanionTheory.Ar.HTChart (dual_comp snd_epsMul)
namespace GlobalTheory.CompanionTheory.HtLink
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} (hξ : IsCptGen ξ)
    {R : Type} [CommRing R] (k₀ : R →+* Ω) (hk : Function.Injective k₀) (x : Spec (CommRingCat.of R) ⟶ X)
    (hx : Spec.map (CommRingCat.ofHom k₀) ≫ x = ξ) (p : PrimeSpectrum R) (q : Cpt ξ) (hp : x p = q.1)
    (hsub : ∀ a, k₀ a ∈ regAt ξ q) :
    ∃ (_ : Algebra R (X.presheaf.stalk q.1)), IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk q.1) ∧
      Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk q.1))) ≫ x = X.fromSpecStalk q.1 ∧
      (genMap ξ q).comp (algebraMap R (X.presheaf.stalk q.1)) = k₀ := by
  obtain ⟨q, hq⟩ := q
  dsimp only at hp
  subst hp
  letI a₀ : Algebra R ((Spec (CommRingCat.of R)).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  have hl : IsLocalization.AtPrime ((Spec (CommRingCat.of R)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  have hu : ∀ s : p.asIdeal.primeCompl, IsUnit (k₀ s) := fun s =>
    IsUnit.mk0 _ fun h => s.2 (by rw [hk (h.trans (map_zero k₀).symm)]; exact p.asIdeal.zero_mem)
  let ψ : ((Spec (CommRingCat.of R)).presheaf.stalk p) →+* Ω := IsLocalization.lift hu
  have hψ : ∀ a, ψ (algebraMap R _ a) = k₀ a := fun a => IsLocalization.lift_eq hu a
  have hψi : Function.Injective ψ := by
    rw [IsLocalization.lift_injective_iff]
    exact fun a b => ⟨fun h => by rw [← hψ, ← hψ, h], fun h => by rw [hk h]⟩
  have h1 := Scheme.SpecMap_stalkMap_fromSpecStalk x (x := p)
  have h2 : (Spec (CommRingCat.of R)).fromSpecStalk p =
      Spec.map (CommRingCat.ofHom (algebraMap R ((Spec (CommRingCat.of R)).presheaf.stalk p))) :=
    Spec.fromSpecStalk_eq' (CommRingCat.of R) p
  have hc : ψ.comp (x.stalkMap p).hom = genMap ξ ⟨x p, hq⟩ := by
    have e1 : Spec.map (CommRingCat.ofHom (ψ.comp (x.stalkMap p).hom)) ≫ X.fromSpecStalk (x p) =
        Spec.map (CommRingCat.ofHom (genMap ξ ⟨x p, hq⟩)) ≫ X.fromSpecStalk (x p) := by
      refine Eq.trans ?_ (hk_stalk ξ ⟨x p, hq⟩).symm
      rw [spec_comp, Category.assoc]
      erw [h1]
      rw [h2, ← Category.assoc, ← spec_comp, show ψ.comp (algebraMap R _) = k₀ from RingHom.ext hψ, hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).1 e1))
  have hca : ∀ a, ∃ a', (x.stalkMap p).hom a' = algebraMap R _ a := fun a => by
    obtain ⟨a', ha'⟩ := hsub a
    exact ⟨a', hψi (by rw [hψ, ← ha', ← hc]; rfl)⟩
  have hbij : Function.Bijective (x.stalkMap p).hom := by
    refine ⟨Function.Injective.of_comp (f := ψ) ?_, fun b => ?_⟩
    · have := hξ.inj ⟨x p, hq⟩
      rw [← hc] at this
      exact this
    · obtain ⟨⟨a, s⟩, hb⟩ := IsLocalization.surj p.asIdeal.primeCompl b
      obtain ⟨a', ha'⟩ := hca a
      obtain ⟨s', hs'⟩ := hca s
      have hus : IsUnit s' := (x.prop p).map_nonunit s'
        (hs' ▸ IsLocalization.map_units _ s)
      obtain ⟨t, ht⟩ := hus.exists_right_inv
      refine ⟨a' * t, ?_⟩
      have ht' := congrArg (x.stalkMap p).hom ht
      rw [map_mul, map_one, hs'] at ht'
      rw [map_mul, ha', ← hb, _root_.mul_assoc, ht', _root_.mul_one]
  haveI : IsIso (x.stalkMap p) := (ConcreteCategory.isIso_iff_bijective _).2 hbij
  let e : ((Spec (CommRingCat.of R)).presheaf.stalk p) ≃+* X.presheaf.stalk (x p) :=
    (asIso (x.stalkMap p)).symm.commRingCatIsoToRingEquiv
  letI alg : Algebra R (X.presheaf.stalk (x p)) :=
    (e.toRingHom.comp (algebraMap R ((Spec (CommRingCat.of R)).presheaf.stalk p))).toAlgebra
  refine ⟨alg, IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofRingEquiv (f := e) fun r => rfl), ?_, ?_⟩
  · have h3 : Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk (x p)))) =
        Spec.map (inv (x.stalkMap p)) ≫ (Spec (CommRingCat.of R)).fromSpecStalk p := by
      rw [h2]
      exact Spec.map_comp (show CommRingCat.of R ⟶ (Spec (CommRingCat.of R)).presheaf.stalk p from
        StructureSheaf.toStalk R p) (inv (x.stalkMap p))
    rw [h3, Category.assoc, ← h1, ← Category.assoc, ← Spec.map_comp]
    simp
    exact Category.id_comp _
  · refine RingHom.ext fun a => ?_
    rw [← hc, ← hψ]
    show ψ ((x.stalkMap p).hom ((inv (x.stalkMap p)).hom (algebraMap R _ a))) = _
    rw [← CommRingCat.comp_apply, IsIso.inv_hom_id]
    rfl
end GlobalTheory.CompanionTheory.HtLink
