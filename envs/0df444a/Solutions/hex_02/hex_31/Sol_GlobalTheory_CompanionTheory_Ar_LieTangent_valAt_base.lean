-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTangent.valAt_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:47.091897+00:00
-- url     : https://prove2.me/submissions/6187bfc3-5f19-4f7b-8504-12faa16e5141

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Theorems.hex_15.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_specializes_of_injective
import Theorems.hex_f2.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_genMap_specializes
import Theorems.hex_e3.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_stalk_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LieTangent
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
open GlobalTheory.CompanionTheory.Ar.LieTangent
open LieInh
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.LieTangent
theorem _root_.solution (hξ : IsCptGen ξ) {R' : Type} [CommRing R'] [IsLocalRing R'] (φ : R →+* R')
    {z : Spec (CommRingCat.of R) ⟶ X} {a : Ω} {r : R} (h : Ar.ValAt ξ z a r) :
    Ar.ValAt ξ (Spec.map (CommRingCat.ofHom φ) ≫ z) a (φ r) := by
  obtain ⟨h, s, rfl, rfl⟩ := h
  have h' := specializes_of_injective (hξ.inj ⟨_, h⟩) (centre_specializes φ z)
  refine ⟨h', X.presheaf.stalkSpecializes (centre_specializes φ z) s, ?_, ?_⟩
  · exact genMap_specializes ⟨centre z, h⟩ h' (centre_specializes φ z) s
  · exact congrArg (fun g => g.hom s) (stalk_base φ z)
end GlobalTheory.CompanionTheory.Ar.LieTangent
