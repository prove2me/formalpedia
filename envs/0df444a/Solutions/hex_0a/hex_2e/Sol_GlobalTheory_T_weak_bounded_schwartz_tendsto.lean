-- Prove2me | solution 1 for GlobalTheory.T.weak_bounded_schwartz_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:20.190207+00:00
-- url     : https://prove2.me/submissions/c6366d56-93b3-41c1-b8ad-b1d152feeba4

import Mathlib
import Definitions.hex_31.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendsto
import Mathlib
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendstoStatement
import Theorems.hex_74.hex_db.Thm_GlobalTheory_schwartz_tendsto_of_weak_of_bdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (f : ℕ → SchwartzMap V ℂ) (f₀ : SchwartzMap V ℂ), (∀ T : SchwartzMap V ℂ →L[ℂ] ℂ, Tendsto (fun j => T (f j)) atTop (𝓝 (T f₀))) → (∀ k n : ℕ, BddAbove (Set.range fun j => SchwartzMap.seminorm ℂ k n (f j))) → Tendsto f atTop (𝓝 f₀) := by
  first | exact @GlobalTheory.schwartz_tendsto_of_weak_of_bdd | exact GlobalTheory.schwartz_tendsto_of_weak_of_bdd | (intros; apply GlobalTheory.schwartz_tendsto_of_weak_of_bdd <;> assumption)
end _root_.GlobalTheory.T
