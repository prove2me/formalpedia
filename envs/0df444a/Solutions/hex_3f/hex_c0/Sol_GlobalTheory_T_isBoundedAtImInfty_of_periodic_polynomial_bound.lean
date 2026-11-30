-- Prove2me | solution 1 for GlobalTheory.T.isBoundedAtImInfty_of_periodic_polynomial_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:30:24.03701+00:00
-- url     : https://prove2.me/submissions/dbd07679-41f5-492b-8cec-39f532b43180

import Mathlib
import Definitions.hex_5c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsBoundedAtImInftyOfPeriodicPolynomialBound
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_f0.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsBoundedAtImInftyOfPeriodicPolynomialBoundStatement
import Theorems.hex_74.hex_f2.Thm_GlobalTheory_isBoundedAtImInfty_of_periodic_of_polyBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (f : ℍ → ℂ) (h : ℕ) (C : ℝ) (A : ℕ), 0 < h → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → (∀ τ : ℍ, f ((h : ℝ) +ᵥ τ) = f τ) → (∀ τ : ℍ, 1 ≤ τ.im → |τ.re| ≤ h → ‖f τ‖ ≤ C * τ.im ^ A) → IsBoundedAtImInfty f := by
  first | exact @GlobalTheory.isBoundedAtImInfty_of_periodic_of_polyBound | exact GlobalTheory.isBoundedAtImInfty_of_periodic_of_polyBound | (intros; apply GlobalTheory.isBoundedAtImInfty_of_periodic_of_polyBound <;> assumption)
end _root_.GlobalTheory.T
