-- Prove2me | Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T20:56:34.849676+00:00
-- url     : https://prove2.me/theorems/368e9b02-56d3-516b-bd96-e3601619d6d4
-- title:
--   Has Deriv At Ec
-- statement:
--   Definitions and structural lemmas for Has Deriv At Ec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/HasDerivAtEc.lean

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open scoped Real ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace PositivityTheory.ThKF0.RealL
def ec (t : ℝ) : ℂ := cexp (2 * π * I * (t : ℂ))
section Phase
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def ph (q : V → ℝ) : SchwartzMap V ℂ →L[ℂ] SchwartzMap V ℂ := SchwartzMap.smulLeftCLM ℂ (fun x => ec (q x))
end Phase
section Inner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def Rel (w : E × E) (f g : SchwartzMap E ℂ) : Prop := ∀ z, g z = ec (⟪z, w.2⟫ + ⟪w.1, w.2⟫ / 2) * f (z + w.1)
def Test (S : Set (E × E)) : Prop := ∃ f₀ : SchwartzMap E ℂ, ∀ T : SchwartzMap E ℂ →L[ℂ] ℂ,
  (∀ w ∈ S, ∀ f g, Rel w f g → T g = T f) → T f₀ = 0 → T = 0
end Inner
end PositivityTheory.ThKF0.RealL
namespace PositivityTheory.ThKF0
open RealL
end PositivityTheory.ThKF0


