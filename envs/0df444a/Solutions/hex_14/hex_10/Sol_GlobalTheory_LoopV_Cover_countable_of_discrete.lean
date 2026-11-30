-- Prove2me | solution 1 for GlobalTheory.LoopV.Cover.countable_of_discrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:23:33.567144+00:00
-- url     : https://prove2.me/submissions/1ccd6ffe-366d-46b4-9084-8c8c46d8bd21

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
import Theorems.hex_ac.hex_ed.Thm_GlobalTheory_LoopV_Cover_finite_norm_le
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
omit [MeasurableSpace E] [BorelSpace E]
namespace GlobalTheory.LoopV.Cover
theorem _root_.solution (Λ : Submodule ℤ E) [DiscreteTopology Λ] : Countable Λ := by
  have : (Λ : Set E).Countable := by
    refine (Set.countable_iUnion fun n : ℕ => (finite_norm_le Λ n).countable).mono fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.2 ⟨n, hx, hn⟩
  exact this.to_subtype
end GlobalTheory.LoopV.Cover
