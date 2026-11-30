-- Prove2me | solution 1 for LevyStochCalc.Ito.JumpSplitting.tendsto_setIntegral_Ioc_prod_nhdsWithin_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:04:16.868484+00:00
-- url     : https://prove2.me/submissions/76e88d2c-d000-47f4-9154-6ad52cc2b93d

import Definitions.hex_6b.hex_9e.Def_SourceProof_e3c42a21d6369475ce8bd189

import Definitions.hex_56.hex_11.Def_LevyStochCalc_Ito_JumpIntegrandLeftLim_F000
import Definitions.hex_6c.hex_6f.Def_LevyStochCalc_Ito_JumpIntegrandLeftLim_F001
import Definitions.hex_a2.hex_cb.Def_LevyStochCalc_Ito_JumpSplittingAllTimes_F000
import Definitions.hex_ad.hex_74.Def_LevyStochCalc_Ito_JumpSplittingAllTimes_F001
import Definitions.hex_65.hex_89.Def_LevyStochCalc_Ito_JumpSplittingAllTimes_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Finite-activity splitting along the left limits of the path

The jump coefficient of a jump diffusion can be evaluated along the left limits of the path
instead of along the path itself. The two integrands agree off a countable set of times, so they
have the same compensated integral, while the pathwise integral against the random measure and
the compensator against the reference intensity are both taken with the left-limit integrand.
The drift carrying the compensator of the left-limit integrand agrees with the drift carrying
that of the path integrand at almost every time of every horizon, so the two build the same
vector Itô process.

## Main definitions

* `LevyStochCalc.Ito.JumpSplitting.leftLimPath` — the left limits of the path of a jump diffusion.
* `LevyStochCalc.Ito.JumpSplitting.jumpSumLeft` — the pathwise sum of the jumps carried by a mark
  set over a time window, with the jump coefficient evaluated at the left limits of the path.
* `LevyStochCalc.Ito.JumpSplitting.continuousDriftLeft` — the drift of a jump diffusion with the
  compensator of the left-limit jump coefficient subtracted.

## Main statements

* `LevyStochCalc.Ito.JumpSplitting.tendsto_jumpSumLeft_nhdsWithin_Ioi` — the left-limit jump sum
  over `(0, ·]` is right-continuous in time.
* `LevyStochCalc.Ito.JumpSplitting.ae_ae_restrict_continuousDriftLeft_eq` and
  `LevyStochCalc.Ito.JumpSplitting.ae_forall_vectorItoProcess_continuousDriftLeft_eq` — the two
  drifts agree at almost every time of every horizon, hence build the same vector Itô process.

## References

* Applebaum, *Lévy Processes and Stochastic Calculus*, 2009, §6.2.
* Ikeda–Watanabe, *SDEs and Diffusion Processes*, 1989, §IV.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Ito.JumpSplitting

universe u v

section WindowContinuity

variable {E : Type v} [MeasurableSpace E]

theorem _root_.solution {κ : Measure (ℝ × E)} {A : Set E}
    (hA : MeasurableSet A) {f : ℝ × E → ℝ} (hf : Measurable f)
    (hint : ∀ T : ℝ, IntegrableOn f (Set.Ioc (0 : ℝ) T ×ˢ A) κ) (t : ℝ) :
    Tendsto (fun s => ∫ q in Set.Ioc (0 : ℝ) s ×ˢ A, f q ∂κ) (𝓝[>] t)
      (𝓝 (∫ q in Set.Ioc (0 : ℝ) t ×ˢ A, f q ∂κ)) := by
  first
  | exact Prove2MeSourceProof.h_e3c42a21d6369475ce8bd189
  | apply Prove2MeSourceProof.h_e3c42a21d6369475ce8bd189 <;> assumption

