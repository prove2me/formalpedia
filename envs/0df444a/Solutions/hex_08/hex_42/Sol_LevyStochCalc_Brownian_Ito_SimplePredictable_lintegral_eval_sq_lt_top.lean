-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.SimplePredictable.lintegral_eval_sq_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:34:14.530745+00:00
-- url     : https://prove2.me/submissions/c64171d2-6cd3-4ee8-a732-ad8eaa504fe6

import Definitions.hex_5c.hex_d8.Def_SourceProof_1031d9d29bf1c82a34c725ef

import Definitions.hex_f1.hex_f4.Def_LevyStochCalc_Brownian_ItoAlgebraSimpleIntegrand_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Simple integrands as integrands of the `L²` Brownian Itô integral

A simple integrand is uniformly bounded in both variables, jointly measurable, square-integrable
on every time window and, when its coefficients are adapted to a filtration, progressively
measurable, so it is an admissible integrand for the `L²` Itô integral in its own right; the two
elementary integrals of adapted simple integrands obey the Itô isometry for their difference at
an intermediate time, and the `L²` Itô integral of a simple integrand agrees almost everywhere
with its elementary integral.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution {T : ℝ} (G : SimplePredictable Ω T)
    (P : Measure Ω) [IsProbabilityMeasure P] (T' : ℝ) (_hT' : 0 < T') :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖G.eval s ω‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
  first
  | exact Prove2MeSourceProof.h_1031d9d29bf1c82a34c725ef
  | apply Prove2MeSourceProof.h_1031d9d29bf1c82a34c725ef <;> assumption

