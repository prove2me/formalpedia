-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.genMap_toStalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:49:14.91771+00:00
-- url     : https://prove2.me/submissions/eb96b4a3-ba5b-4625-b5e1-9e91b4b6d85a

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {B : Type} [CommRing B] (θ : B →+* Ω) (p : Spec (.of B))
    (h : genPt (Spec.map (CommRingCat.ofHom θ)) ⤳ p) (b : B) :
    genMap (Spec.map (CommRingCat.ofHom θ)) ⟨p, h⟩ ((StructureSheaf.toStalk B p).hom b) = θ b := by
  have h1 := Scheme.germ_stalkClosedPointTo_Spec (R := .of B) (S := .of Ω) (CommRingCat.ofHom θ)
  have h4 : (Spec (.of B)).presheaf.germ ⊤ p trivial ≫ (Spec (.of B)).presheaf.stalkSpecializes h ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom θ)) =
      (Scheme.ΓSpecIso (.of B)).hom ≫ CommRingCat.ofHom θ := by
    refine Eq.trans ?_ h1
    exact TopCat.Presheaf.germ_stalkSpecializes_assoc (Spec (.of B)).presheaf (U := ⊤) (y := p) trivial h _
  have h5 := congrArg (fun k => k.hom ((Scheme.ΓSpecIso (.of B)).inv.hom b)) h4
  have h6 : ((Scheme.ΓSpecIso (.of B)).hom ≫ CommRingCat.ofHom θ).hom
      ((Scheme.ΓSpecIso (.of B)).inv.hom b) = θ b := by
    simp
  exact h5.trans h6
end GlobalTheory.CompanionTheory.Ar.ClSch
