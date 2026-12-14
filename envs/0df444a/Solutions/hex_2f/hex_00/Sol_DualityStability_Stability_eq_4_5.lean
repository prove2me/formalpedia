-- Prove2me | solution 1 for DualityStability.Stability.eq_4_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:16.850042+00:00
-- url     : https://prove2.me/submissions/4c7515b5-7da5-48e1-9662-3bc559b38a2b

import Mathlib
import Definitions.hex_f7.hex_ac.Def_DualityStability_Stability_ConvexFunction
import Definitions.hex_bc.hex_9e.Def_DualityStability_Stability_perturbInf

open DualityStability.Stability
open scoped Pointwise

theorem solution {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    (A : E →L[ℝ] F) (f : E → EReal) (g : F → EReal)
    (hf : ProperConvexFn f) (hf_lsc : LowerSemicontinuous f)
    (hg : ProperConcaveFn g) (hg_usc : UpperSemicontinuous g)
    (hx : ∃ x : E, f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ g (A x) ≠ ⊥ ∧ g (A x) ≠ ⊤ ∧ ContinuousAt g (A x)) :
    (A '' {x : E | f x < ⊤} ∩ interior {y : F | ⊥ < g y}).Nonempty ∧
      (0 : F) ∈ A '' {x : E | f x < ⊤} - interior {y : F | ⊥ < g y} ∧
      A '' {x : E | f x < ⊤} - interior {y : F | ⊥ < g y} ⊆
        interior (A '' {x : E | f x < ⊤} - {y : F | ⊥ < g y}) := by
  obtain ⟨x, _, hfx, hgAx, _, hcont⟩ := hx
  have hC : A x ∈ A '' {x : E | f x < ⊤} := ⟨x, lt_top_iff_ne_top.mpr hfx, rfl⟩
  have hD : A x ∈ interior {y : F | ⊥ < g y} :=
    mem_interior_iff_mem_nhds.mpr
      (hcont.preimage_mem_nhds (Ioi_mem_nhds (bot_lt_iff_ne_bot.mpr hgAx)))
  exact ⟨⟨A x, hC, hD⟩, Set.mem_sub.mpr ⟨A x, hC, A x, hD, sub_self _⟩,
    subset_interior_sub_right⟩
