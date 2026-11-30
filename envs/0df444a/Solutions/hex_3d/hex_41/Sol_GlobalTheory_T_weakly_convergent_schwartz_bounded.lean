-- Prove2me | solution 1 for GlobalTheory.T.weakly_convergent_schwartz_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:09.041595+00:00
-- url     : https://prove2.me/submissions/caa970e2-0a71-4294-be48-9131ff07bb40

import Mathlib
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyConvergentSchwartzBounded
import Mathlib
import Definitions.hex_3c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyConvergentSchwartzBoundedStatement
import Theorems.hex_96.hex_bd.Thm_GlobalTheory_SchwartzMap_bddAbove_seminorm_of_weak_tendsto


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
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (f : ℕ → SchwartzMap V ℂ) (f₀ : SchwartzMap V ℂ), (∀ T : SchwartzMap V ℂ →L[ℂ] ℂ, Tendsto (fun j => T (f j)) atTop (𝓝 (T f₀))) → ∀ k n : ℕ, BddAbove (Set.range fun j => SchwartzMap.seminorm ℂ k n (f j)) := by
  first | exact @GlobalTheory.SchwartzMap.bddAbove_seminorm_of_weak_tendsto | exact GlobalTheory.SchwartzMap.bddAbove_seminorm_of_weak_tendsto | (intros; apply GlobalTheory.SchwartzMap.bddAbove_seminorm_of_weak_tendsto <;> assumption)
end _root_.GlobalTheory.T
