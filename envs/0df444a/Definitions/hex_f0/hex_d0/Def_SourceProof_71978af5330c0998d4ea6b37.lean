-- Prove2me | Definitions.hex_f0.hex_d0.Def_SourceProof_71978af5330c0998d4ea6b37
-- name    : SourceProof_71978af5330c0998d4ea6b37
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:53:07.315882+00:00
-- url     : https://prove2.me/theorems/f0d00d4c-b631-58ba-a3a8-a64d0851c5b1
-- title:
--   Source proof: komlos step
-- statement:
--   This module preserves the source proof of komlos step in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L267-L297

import Definitions.hex_9c.hex_c0.Def_BrownianMotion_StochasticIntegral_Komlos_F001
import Definitions.hex_e6.hex_12.Def_SourceProof_70b3fac99d8aa20b1e0f8bb6
import Definitions.hex_53.hex_5c.Def_SourceProof_903eaf40ceb02a50e8a6528a
import Definitions.hex_33.hex_d7.Def_SourceProof_a755254fb8ea7e90f5f58197
import Definitions.hex_ac.hex_71.Def_SourceProof_ba3945b4db62481c4d2382ff
import Definitions.hex_3d.hex_4b.Def_SourceProof_c2fef1774abeb13d84f99ef7

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/

@[expose] public section

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

theorem _root_.Prove2MeSourceProof.h_71978af5330c0998d4ea6b37 {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M) (k : ℕ)
  (cw : ℕ → ℕ → StdSimplex ℝ ℕ) :
  ∃ (cw_new : ℕ → ℕ → StdSimplex ℝ ℕ),
    (∃ glim : E, Tendsto (komlosFormula x cw_new (k+1) (k+1)) atTop (𝓝 glim))
    ∧ (∀ i ≤ k, cw_new i = cw i) ∧ (∀ n, ∀ m < n, (cw_new (k+1) n).weights m = 0) := by
  let gtilde := fun n ↦ (Convexity.iteratedComb cw k n).weights.sum (fun m cwm ↦ cwm • (x (k+1) m))
  obtain ⟨M, hM⟩ := hx (k+1)
  have gtilde_bound : ∃ M, ∀ n, ‖gtilde n‖ ≤ M := ⟨M, _root_.Prove2MeSourceProof.h_c2fef1774abeb13d84f99ef7 hM⟩
  obtain ⟨g_step, gstep_conv, glim, hglim⟩ := _root_.Prove2MeSourceProof.h_70b3fac99d8aa20b1e0f8bb6 (gtilde_bound)
  obtain ⟨cw_step, ⟨hzero, g_step_eq_gtilde⟩⟩ : ∃ w : ℕ → StdSimplex ℝ ℕ,
    (∀ n, ∀ m < n, (w n).weights m = 0) ∧
      ∀ n, g_step n = (w n).weights.sum (fun i wi ↦ wi • gtilde i) := by
    let existence (n : ℕ) := _root_.Prove2MeSourceProof.h_903eaf40ceb02a50e8a6528a gstep_conv n
    exact ⟨fun n ↦ Classical.choose (existence n), And.intro
      (fun n ↦ (Classical.choose_spec (existence n)).2)
      (fun n ↦ (Classical.choose_spec (existence n)).1)⟩
  let cw_new := Function.update cw (k+1) cw_step
  have g_step_eq (n : ℕ) : g_step n =
    (Convexity.iteratedComb cw_new (k + 1) n).weights.sum (fun m cwm ↦ cwm • x (k+1) m) := by
    have aux : (Convexity.iteratedComb cw_new (k + 1) n)
      = (iConvexComb (cw_step n) (Convexity.iteratedComb cw k)) := by
      unfold cw_new
      rw [Convexity.iteratedComb, Function.update_self, _root_.Prove2MeSourceProof.h_ba3945b4db62481c4d2382ff]
      grind
    rw [g_step_eq_gtilde n, aux, ← _root_.Prove2MeSourceProof.h_a755254fb8ea7e90f5f58197]
  use cw_new
  refine ⟨?_, by grind, ?_⟩
  · use glim; exact Tendsto.congr g_step_eq hglim
  · unfold cw_new
    simp only [Function.update_self]
    exact hzero
-- todo: check measurability hypothesis/conclusion


