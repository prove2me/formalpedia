-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.cMor_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:45.104633+00:00
-- url     : https://prove2.me/submissions/383c7771-f57e-450b-af7c-f593f8c37092

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
import Theorems.hex_15.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_iota_injective
import Theorems.hex_9b.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_iota_surjective_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.BT.Tan
variable {S : Scheme.{0}} {R : Type} [CommRing R] (x : Spec (CommRingCat.of R) ⟶ S)
  (V : Type) [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
namespace GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
theorem _root_.solution {Z : Over S} (f g : ob x V ⟶ Z) (h : cMor x V ≫ f = cMor x V ≫ g) : f = g := by
  ext1
  have h₀ : (cMor x V).left ≫ f.left = (cMor x V).left ≫ g.left := congrArg CommaMorphism.left h
  have h₁ : Function.Surjective (cMor x V).left := iota_surjective_spec
  have h₂ : IsSchemeTheoreticallyDominant (cMor x V).left :=
    std_of_inj (CommRingCat.ofHom (iota : TrivSqZeroExt R V →+* _)) iota_injective
  have h₃ : QuasiCompact (cMor x V).left :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (iota : TrivSqZeroExt R V →+* _))))
  exact epi_of_surj (cMor x V).left h₁ f.left g.left h₀
end GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
