-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.coerB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:36:18.642051+00:00
-- url     : https://prove2.me/submissions/80ea889a-bb14-44d9-b397-8e920bc22ffd

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.CompanionTheory.FcConcT
theorem _root_.solution (M : Submodule ℂ H) (Ω : M →ₗ[ℂ] M)
    (hsym : ∀ x y : M, ⟪(Ω x : H), y⟫_ℂ = ⟪(x : H), Ω y⟫_ℂ) (x : M) :
    ‖(x : H)‖ ^ 2 + ‖(Ω x : H)‖ ^ 2 = (⟪(x : H) + (Ω (Ω x) : H), (x : H)⟫_ℂ).re := by
  have e1 : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
  have e2 : (⟪(Ω x : H), (Ω x : H)⟫_ℂ).re = ‖(Ω x : H)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (Ω x : H)
  rw [inner_add_left, hsym (Ω x) x, Complex.add_re, e1, e2]
end GlobalTheory.CompanionTheory.FcConcT
