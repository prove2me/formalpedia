-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LocModel.isProper_of_coordTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:39:11.068985+00:00
-- url     : https://prove2.me/submissions/5e7612a1-f55f-4182-b5b1-38120d42845b

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_15.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_coord_point_extends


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
theorem _root_.solution {κ : Type} [Finite κ] {x : κ → Ω} (hall : ∀ q : X, genPt ξ ⤳ q)
    (hT : CoordTie ℤ ξ x) (s : X ⟶ Spec (CommRingCat.of ℤ)) [LocallyOfFiniteType s] [QuasiCompact s] :
    IsProper s := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  have : QuasiSeparated s := (quasiSeparated_iff_quasiSeparatedSpace s).2 inferInstance
  refine IsProper.of_valuativeCriterion s fun S => ?_
  let V : ValuationSubring S.K := (ValuationRing.valuation S.R S.K).valuationSubring
  have hV : ∀ a : S.R, algebraMap S.R S.K a ∈ V := fun a =>
    (ValuationRing.mem_integer_iff S.R S.K _).2 ⟨a, rfl⟩
  let f : S.R →+* V := (algebraMap S.R S.K).codRestrict V hV
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact IsFractionRing.injective S.R S.K (congrArg Subtype.val h)
    · rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := (ValuationRing.mem_integer_iff S.R S.K y).1 hy
      exact ⟨a, rfl⟩
  let eH : CommRingCat.of S.R ≅ CommRingCat.of V := (RingEquiv.ofBijective f hf).toCommRingCatIso
  have hc : eH.hom ≫ CommRingCat.ofHom (algebraMap V S.K) = CommRingCat.ofHom (algebraMap S.R S.K) := by
    ext a
    rfl
  have hc' : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) =
      Spec.map (CommRingCat.ofHom (algebraMap V S.K)) ≫ Spec.map eH.hom := by
    rw [← Spec.map_comp, hc]
  have hi : Spec.map eH.hom ≫ Spec.map eH.inv = 𝟙 _ := by
    rw [← Spec.map_comp, eH.inv_hom_id, Spec.map_id]
  have hi' : Spec.map eH.inv ≫ Spec.map eH.hom = 𝟙 _ := by
    rw [← Spec.map_comp, eH.hom_inv_id, Spec.map_id]
  obtain ⟨z, ⟨-, hz⟩, huniq⟩ := coord_point_extends X Ω ξ κ x hT S.K V S.i₁ (hall _)
  let L : S.commSq.LiftStruct :=
    { l := Spec.map eH.inv ≫ z
      fac_left := by
        rw [hc', Category.assoc, reassoc_of% hi, hz]
      fac_right := specZIsTerminal.hom_ext _ _ }
  refine ⟨⟨⟨L⟩, fun L' => ?_⟩⟩
  have h1 : Spec.map eH.hom ≫ L'.l = z := by
    refine huniq _ ⟨hall _, ?_⟩
    rw [← Category.assoc, ← hc']
    exact L'.fac_left
  apply CommSq.LiftStruct.ext
  change L'.l = Spec.map eH.inv ≫ z
  rw [← h1, reassoc_of% hi']
end GlobalTheory.CompanionTheory.Ar.Flat.LocModel
