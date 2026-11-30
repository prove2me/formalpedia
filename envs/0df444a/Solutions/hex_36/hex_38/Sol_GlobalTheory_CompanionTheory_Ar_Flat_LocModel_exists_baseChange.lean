-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LocModel.exists_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:34:35.661252+00:00
-- url     : https://prove2.me/submissions/8cf4b87e-3621-48fc-bf48-293d826a122e

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
import Theorems.hex_e0.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PushLoc_dominates_id
import Theorems.hex_fc.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PushLoc_isCptGen_of
import Theorems.hex_57.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PushLoc_regAt_emb
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_3c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_map_genPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocModel
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.LocModel
theorem _root_.solution {R O : Type} [CommRing R] [CommRing O] [Algebra R O] (M : Submonoid R) [IsLocalization M O]
    [Algebra O Ω] (hall : ∀ q : X, genPt ξ ⤳ q) (hG : IsCptGen ξ) (t : X ⟶ Spec (CommRingCat.of R)) [IsProper t]
    (ht : ξ ≫ t = Spec.map (CommRingCat.ofHom ((algebraMap O Ω).comp (algebraMap R O))))
    (hst : ∀ (p : Cpt ξ) (ρ : R →+* X.presheaf.stalk p.1),
      (∀ a, genMap ξ p (ρ a) = algebraMap O Ω (algebraMap R O a)) →
        X.fromSpecStalk p.1 ≫ t = Spec.map (CommRingCat.ofHom ρ : CommRingCat.of R ⟶ X.presheaf.stalk p.1)) :
    ∃ (X' : Scheme.{0}) (ξ' : Spec (CommRingCat.of Ω) ⟶ X') (s : X' ⟶ Spec (CommRingCat.of O)) (g : X' ⟶ X),
      IsProper s ∧ ξ' ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) ∧ ξ' ≫ g = ξ ∧ IsCptGen ξ' ∧
        (∀ q' : X', genPt ξ' ⤳ q') ∧
        (∀ (p' : Cpt ξ') (p : Cpt ξ), p.1 = g p'.1 → ∀ a : Ω, a ∈ regAt ξ' p' ↔ a ∈ regAt ξ p) ∧
        ∀ p : Cpt ξ, (∀ b : O, algebraMap O Ω b ∈ regAt ξ p) → ∃ p' : Cpt ξ', g p'.1 = p.1 := by
  let j : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom (algebraMap R O))
  have : IsPreimmersion j := IsPreimmersion.of_isLocalization M
  have hcomp : ξ ≫ t = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) ≫ j := by
    rw [ht, ← Spec.map_comp]
    rfl
  let ξ' := pullback.lift ξ (Spec.map (CommRingCat.ofHom (algebraMap O Ω))) hcomp
  have hg : ξ' ≫ pullback.fst t j = ξ := pullback.lift_fst _ _ _
  have hs : ξ' ≫ pullback.snd t j = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) := pullback.lift_snd _ _ _
  have hD : Dominates ξ' ξ (pullback.fst t j) (RingHom.id Ω) := PushLoc.dominates_id hg
  have hgp : pullback.fst t j (genPt ξ') = genPt ξ := hD.map_genPt
  have hall' : ∀ q' : (pullback t j : Scheme.{0}), genPt ξ' ⤳ q' := by
    intro q'
    refine ((pullback.fst t j).isEmbedding.isInducing.specializes_iff).1 ?_
    rw [hgp]
    exact hall _
  refine ⟨pullback t j, ξ', pullback.snd t j, pullback.fst t j, inferInstance, hs, hg,
    PushLoc.isCptGen_of hg hG, hall', fun p' p hp a => ?_, fun p hp => ?_⟩
  · have e : p = PushLoc.emb hD p' := Subtype.ext hp
    rw [e, PushLoc.regAt_emb hD p']
  · let E : X.presheaf.stalk p.1 ≃+* (genMap ξ p).range :=
      RingEquiv.ofBijective (genMap ξ p).rangeRestrict
        ⟨fun a b h => hG.inj p (congrArg Subtype.val h), (genMap ξ p).rangeRestrict_surjective⟩
    let ρ : O →+* X.presheaf.stalk p.1 :=
      E.symm.toRingHom.comp ((algebraMap O Ω).codRestrict (genMap ξ p).range hp)
    have hρ : ∀ b, genMap ξ p (ρ b) = algebraMap O Ω b := fun b =>
      congrArg Subtype.val (E.apply_symm_apply ((algebraMap O Ω).codRestrict (genMap ξ p).range hp b))
    have h1 : X.fromSpecStalk p.1 ≫ t =
        Spec.map (CommRingCat.ofHom ρ : CommRingCat.of O ⟶ X.presheaf.stalk p.1) ≫ j := by
      rw [hst p (ρ.comp (algebraMap R O)) fun a => hρ _, ← Spec.map_comp]
      rfl
    let w := pullback.lift (X.fromSpecStalk p.1) _ h1
    refine ⟨⟨w (IsLocalRing.closedPoint _), hall' _⟩, ?_⟩
    have e : w ≫ pullback.fst t j = X.fromSpecStalk p.1 := pullback.lift_fst _ _ _
    refine (Scheme.Hom.comp_apply w (pullback.fst t j) _).symm.trans ?_
    rw [e]
    exact Scheme.fromSpecStalk_closedPoint
end GlobalTheory.CompanionTheory.Ar.Flat.LocModel
