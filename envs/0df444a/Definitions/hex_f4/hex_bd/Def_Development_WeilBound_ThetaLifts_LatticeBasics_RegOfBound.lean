-- Prove2me | Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T12:20:58.030663+00:00
-- url     : https://prove2.me/theorems/f4bdfeb4-2240-5039-a347-be767815a08c
-- title:
--   Reg Of Bound
-- statement:
--   Definitions and structural lemmas for Reg Of Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl.An
open Filter Topology Metric
open scoped BoundedContinuousFunction
variable {X : Type} {h : X → ℝ}
variable [TopologicalSpace X] {g g' : ℂ → X → ℂ} {S S' : Set ℂ} {s₀ : ℂ}
variable (h g S) in

structure RegOn : Prop where
  hol : ∀ x, DifferentiableOn ℂ (g · x) S
  cont : ContinuousOn (fun y : ℂ × X => g y.1 y.2) (S ×ˢ Set.univ)
  grow : ∃ (C : ℝ) (N : ℕ), ∀ s ∈ S, ∀ x, ‖g s x‖ ≤ C * h x ^ N
variable (h g s₀) in

def Reg : Prop := ∃ S ∈ 𝓝 s₀, RegOn h g S
end GlobalTheory.ThK.Dbl.An
end


