-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.small_descent_H1_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:06:45.198922+00:00
-- url     : https://prove2.me/submissions/6b1dff37-9f07-484e-9f90-53781ead78e8

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_c9.hex_46.Thm_GlobalTheory_Cris_SmallDescent_Gen_sep
import Theorems.hex_f1.hex_48.Thm_GlobalTheory_Cris_SmallDescent_Gen_glue
import Theorems.hex_10.hex_de.Thm_GlobalTheory_Cris_SmallDescent_isSmall_of_hom
import Theorems.hex_e6.hex_26.Thm_GlobalTheory_Cris_SmallDescent_sep
import Theorems.hex_4d.hex_a2.Thm_GlobalTheory_Cris_SmallDescent_glue
import Theorems.hex_86.hex_0b.Thm_GlobalTheory_Cris_SmallDescent_triv
import Theorems.hex_a0.hex_18.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyOne_class
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
variable {K : Type} {U : K → X.Opens}
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution (hU : ⨆ i, U i = ⊤) :
    Function.Surjective (CoefMap.restrict (O κ s) (IsSmall κ s U).ι).pull1 := by
  intro c
  obtain ⟨f, rfl⟩ := H1.mk_surjective _ c
  let f' : ∀ {S S' : Thick κ s} (_ : S ⟶ S'), IsSmall κ s U S → S'.B := fun {S S'} u h ↦
    f.1 ⟨S, h⟩ ⟨S', isSmall_of_hom u h⟩ ⟨u⟩
  choose e he using triv hU f' fun {S S' S''} u v h h' ↦
    Z1.comp f (T := ⟨S, h⟩) (T' := ⟨S', h'⟩) (T'' := ⟨S'', isSmall_of_hom v h'⟩) ⟨u⟩ ⟨v⟩
  choose F hF using fun (T T' : Thick κ s) (φ : T ⟶ T') ↦ glue hU (T := T')
    (fun S a h ↦ e T S (φ ≫ a) h - e T' S a h) fun S S' a u h h' ↦ by
      have h1 := he T S S' (φ ≫ a) u h h'
      have h2 := he T' S S' a u h h'
      rw [Category.assoc] at h1
      rw [map_sub]
      linear_combination (exp := 1) h1 - h2
  refine ⟨H1.mk _ ⟨F, fun T T' T'' φ ψ ↦ ?_⟩, ?_⟩
  · change F T T'' (φ ≫ ψ) = ψ.φ (F T T' φ) + F T' T'' ψ
    refine sep hU fun S a h ↦ ?_
    rw [map_add, ← Thick.comp_φ, hF _ _ _ _ _ h, hF _ _ _ _ _ h, hF _ _ _ _ _ h, Category.assoc]
    ring
  · rw [CoefMap.pullCohomologyOne_class, H1.mk_eq_mk]
    refine ⟨fun T ↦ -e T.obj T.obj (𝟙 _) T.property, ?_⟩
    funext T T' φ
    change -e T'.obj T'.obj (𝟙 _) T'.property - φ.hom.φ (-e T.obj T.obj (𝟙 _) T.property) =
      F T.obj T'.obj φ.hom - f' φ.hom T.property
    have h1 := hF _ _ φ.hom _ (𝟙 _) T'.property
    have h2 := he _ _ _ (𝟙 _) φ.hom T.property T'.property
    rw [Thick.id_φ, Category.comp_id] at h1
    rw [Category.id_comp] at h2
    rw [h1, h2, map_neg]
    ring
end GlobalTheory.Cris.SmallDescent
