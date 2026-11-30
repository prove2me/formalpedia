-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.twice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:28:26.423308+00:00
-- url     : https://prove2.me/submissions/3e88b6fc-c612-449a-a2b0-3f06462af2b5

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
theorem _root_.solution (M : Submodule ℂ H) (Ω : M →ₗ[ℂ] M) (S : H →L[ℂ] H)
    (hS : ∀ x : M, ∃ v : M, (v : H) = S x ∧ (Ω v : H) = S (Ω x)) (x : M) :
    ∃ v : M, (v : H) = S x ∧ (Ω (Ω v) : H) = S (Ω (Ω x)) := by
  obtain ⟨v, hv, hv'⟩ := hS x
  obtain ⟨u, hu, hu'⟩ := hS (Ω x)
  have e : u = Ω v := Subtype.ext (hu.trans hv'.symm)
  exact ⟨v, hv, by rw [← e]; exact hu'⟩
end GlobalTheory.CompanionTheory.FcConcT
