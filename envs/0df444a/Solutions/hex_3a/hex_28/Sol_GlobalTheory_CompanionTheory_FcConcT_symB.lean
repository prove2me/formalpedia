-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.symB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:29:52.411553+00:00
-- url     : https://prove2.me/submissions/d4d66cfa-aab1-4cbb-96f2-bcb902ff4b3b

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
    (hsym : ∀ x y : M, ⟪(Ω x : H), y⟫_ℂ = ⟪(x : H), Ω y⟫_ℂ) (x y : M) :
    ⟪(x : H) + (Ω (Ω x) : H), (y : H)⟫_ℂ = ⟪(x : H), (y : H) + (Ω (Ω y) : H)⟫_ℂ := by
  rw [inner_add_left, inner_add_right, hsym (Ω x) y, hsym x (Ω y)]
end GlobalTheory.CompanionTheory.FcConcT
