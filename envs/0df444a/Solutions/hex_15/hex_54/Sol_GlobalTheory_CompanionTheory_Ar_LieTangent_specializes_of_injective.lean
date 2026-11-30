-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTangent.specializes_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:20:23.240131+00:00
-- url     : https://prove2.me/submissions/ea79490d-4e8c-4a3f-b507-16d5c937fd6e

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway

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
theorem _root_.solution {p : Cpt ξ} (hp : Function.Injective (genMap ξ p)) {y : X} (hy : y ⤳ p.1) :
    genPt ξ ⤳ y := by
  have hr : y ∈ Set.range (X.fromSpecStalk p.1) := by
    rw [Scheme.range_fromSpecStalk]; exact hy
  obtain ⟨t, rfl⟩ := hr
  have e : genPt ξ = X.fromSpecStalk p.1 (genPt (CptModel.pt (genMap ξ p))) :=
    congrArg (fun g => g (IsLocalRing.closedPoint Ω)) (spec_genMap ξ p).symm
  have h2 : genPt (CptModel.pt (genMap ξ p)) ⤳ t := (PrimeSpectrum.le_iff_specializes _ _).1 (by
    change (genPt (CptModel.pt (genMap ξ p))).asIdeal ≤ _
    rw [CptModel.genPt_asIdeal, (RingHom.injective_iff_ker_eq_bot _).1 hp]
    exact bot_le)
  have h3 := h2.map (X.fromSpecStalk p.1).continuous
  rwa [← e] at h3
end GlobalTheory.CompanionTheory.Ar.LieTangent
