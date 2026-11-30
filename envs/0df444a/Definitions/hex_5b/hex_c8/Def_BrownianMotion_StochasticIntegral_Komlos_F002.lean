-- Prove2me | Definitions.hex_5b.hex_c8.Def_BrownianMotion_StochasticIntegral_Komlos_F002
-- name    : BrownianMotion_StochasticIntegral_Komlos_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:05:37.943055+00:00
-- url     : https://prove2.me/theorems/5bc8af10-e4b4-49e8-9a5a-8cf9a192d0a0
-- title:
--   BrownianMotion definitions: Komlos
-- statement:
--   This module preserves the definitions and supporting declarations in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L299-L343

import Definitions.hex_9c.hex_c0.Def_BrownianMotion_StochasticIntegral_Komlos_F001
import Definitions.hex_f0.hex_d0.Def_SourceProof_71978af5330c0998d4ea6b37
import Definitions.hex_c5.hex_ed.Def_SourceProof_fdebe5d5d49f6961eb7350d0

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

private noncomputable def komlosStage {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M)
    (stage : ℕ) :
    { w : ℕ → ℕ → StdSimplex ℝ ℕ // ∀ k ≤ stage, ∀ n, ∀ m < n, (w k n).weights m = 0 } :=
  match stage with
  | 0 => by
      use Classical.choose (_root_.Prove2MeSourceProof.h_fdebe5d5d49f6961eb7350d0 hx)
      intro k hk
      rw [show k=0 by grind]
      exact (Classical.choose_spec (_root_.Prove2MeSourceProof.h_fdebe5d5d49f6961eb7350d0 hx)).2
  | stage+1 => by
      let ⟨previous, hprevious⟩ := komlosStage hx stage
      let step := _root_.Prove2MeSourceProof.h_71978af5330c0998d4ea6b37 hx stage previous
      use Classical.choose step
      intro k _
      let ⟨_, transfer, zero⟩ := Classical.choose_spec step
      by_cases hk: k=stage+1
      · rw [hk]
        exact zero
      · replace hk : k ≤ stage := by grind
        rw [transfer k hk]
        exact hprevious k hk
private lemma komlosStage_lim {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M) (k : ℕ) :
  (∃ glim : E, Tendsto (komlosFormula x (komlosStage hx k) k k) atTop (𝓝 glim)) := by
  induction k with
  | zero => exact (Classical.choose_spec (_root_.Prove2MeSourceProof.h_fdebe5d5d49f6961eb7350d0 hx)).1
  | succ k _ => exact Classical.choose_spec (_root_.Prove2MeSourceProof.h_71978af5330c0998d4ea6b37 hx k (komlosStage hx k)) |>.1
private lemma komlosStage_congr_succ {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M)
    (k i : ℕ) (hi : i ≤ k) :
    (komlosStage hx k).val i = (komlosStage hx (k+1)).val i := by
  let aux := _root_.Prove2MeSourceProof.h_71978af5330c0998d4ea6b37 hx k (komlosStage hx k)
  let ⟨_, aux2, _⟩ := Classical.choose_spec aux
  exact Eq.symm (aux2 i hi)
private lemma komlosStage_congr {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M)
    (i k : ℕ) (hi : i ≤ k) : (komlosStage hx i).val i = (komlosStage hx k).val i := by
  let n := k-i
  suffices (komlosStage hx i).val i = (komlosStage hx (i+n)).val i by
    rwa [show k = i + (k - i) by grind]
  induction n with
  | zero => rfl
  | succ n hn =>
  rw [← add_assoc, hn]
  apply komlosStage_congr_succ hx (i+n) i (by grind)
-- todo: check measurability hypothesis/conclusion


