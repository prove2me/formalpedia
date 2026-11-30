-- Prove2me | solution 2 for LevyStochCalc.Ito.Picard.lintegral_lintegral_sq_lt_top_of_supL2
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:18:27.073843+00:00
-- url     : https://prove2.me/submissions/25d419da-1b5c-45b2-b2b8-29eeded4c854

import Definitions.hex_cd.hex_64.Def_SourceProof_1cfc3aa11ae6a425fc4b5453

import Definitions.hex_48.hex_60.Def_LevyStochCalc_Ito_PicardLocality_F000
import Definitions.hex_73.hex_26.Def_LevyStochCalc_Ito_PicardLocality_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Solutions of the SDE on a window

`SolvesOn` records that a path map satisfies the jump-diffusion integral equation at every time
of `[0, T]`, in the `picardStep` form; the integrand hypotheses that make the two stochastic
integrals well-typed are bundled existentially, as in
`LevyStochCalc.Ito.Setting.JumpDiffusion.is_solution`, so that a solution can be re-read with any
proof of them. Two solutions on a common window and a common filtration agree, by the Bielecki
contraction.
-/

open MeasureTheory ProbabilityTheory LevyStochCalc.Probability
open scoped NNReal ENNReal

namespace LevyStochCalc.Ito.Picard

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
variable {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ}

/-! ### From an `S²` bound to the time-integrated energy -/

theorem _root_.solution {Z : ℝ → Ω → (Fin n → ℝ)}
    (hS : ∀ T' : ℝ, 0 < T' →
      ∫⁻ ω, (⨆ t : Set.Icc (0 : ℝ) T', ∑ i, (‖Z (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2) ∂P < ⊤)
    (b : ℝ) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) b,
      ∑ i, (‖Z s ω i‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
  first
  | exact Prove2MeSourceProof.h_1cfc3aa11ae6a425fc4b5453
  | apply Prove2MeSourceProof.h_1cfc3aa11ae6a425fc4b5453 <;> assumption

