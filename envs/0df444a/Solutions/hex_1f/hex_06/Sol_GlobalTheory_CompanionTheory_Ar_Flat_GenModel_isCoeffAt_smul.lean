-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GenModel.isCoeffAt_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:03:34.880077+00:00
-- url     : https://prove2.me/submissions/c960cf0b-e0fd-4a5e-8a00-bc35ea40383b

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenModel
theorem _root_.solution {A B : Lat ξ E} {p q : ℕ} {a : ⋀[Ω]^p E} {b : ⋀[Ω]^q E} {x : Cpt ξ} {f c d : Ω}
    (hc : c ≠ 0) (hd : d ≠ 0) (h : IsCoeffAt A B p q a b x f) :
    IsCoeffAt A B p q (c • a) (d • b) x (c * f / d) := by
  obtain ⟨α, β, hα, hβ, hA, hB, e1⟩ := h
  refine ⟨α / c, β / d, div_ne_zero hα hc, div_ne_zero hβ hd, ?_, ?_, ?_⟩
  · rw [hA, smul_smul, div_mul_cancel₀ _ hc]
  · rw [hB, smul_smul, div_mul_cancel₀ _ hd]
  · rw [← e1]
    field_simp
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
