-- Prove2me | solution 1 for GlobalTheory.T.schwartz_tendsto_of_pointwise_uniform_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:54.867783+00:00
-- url     : https://prove2.me/submissions/7c1cdd93-e55b-4c4b-accd-62d0473d04ef

import Mathlib
import Definitions.hex_0b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTendstoOfPointwiseUniformBounds
import Mathlib
import Definitions.hex_27.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTendstoOfPointwiseUniformBoundsStatement
import Theorems.hex_dd.hex_fd.Thm_GlobalTheory_schwartz_tendsto_of_pointwise_of_uniform_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (F : ℕ → SchwartzMap V ℂ) (F0 : SchwartzMap V ℂ),
    (∀ v, Tendsto (fun m => F m v) atTop (𝓝 (F0 v))) →
    (∀ k n : ℕ, ∃ C : ℝ, ∀ m v, ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (F m) v‖ ≤ C) →
    Tendsto F atTop (𝓝 F0) := by
  first | exact @GlobalTheory.schwartz_tendsto_of_pointwise_of_uniform_bound | exact GlobalTheory.schwartz_tendsto_of_pointwise_of_uniform_bound | (intros; apply GlobalTheory.schwartz_tendsto_of_pointwise_of_uniform_bound <;> assumption)
end _root_.GlobalTheory.T
