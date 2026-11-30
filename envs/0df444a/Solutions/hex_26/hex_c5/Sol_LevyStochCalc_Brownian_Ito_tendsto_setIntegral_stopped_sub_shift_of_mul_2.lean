-- Prove2me | solution 2 for LevyStochCalc.Brownian.Ito.tendsto_setIntegral_stopped_sub_shift_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:19:29.888156+00:00
-- url     : https://prove2.me/submissions/f90f25b4-059a-47db-8c4f-27ff4ca1e661

import Definitions.hex_be.hex_79.Def_SourceProof_25e3d60ed503f0b298015a7e

import Definitions.hex_e6.hex_78.Def_LevyStochCalc_Brownian_ItoCutoff_F001
import Definitions.hex_c1.hex_66.Def_LevyStochCalc_Brownian_ItoCutoff_F002
import Definitions.hex_64.hex_a7.Def_LevyStochCalc_Brownian_ItoCutoff_F003
import Definitions.hex_bd.hex_27.Def_LevyStochCalc_Ito_ItoFormulaIncrement_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Passing to the limit in a shifted Itô formula

A shift of the argument of a `C²` function by a random vector is approximated by shifts along a
sequence of random vectors converging to it pointwise. Each term of the resulting identity
converges: the boundary term by continuity of the function, the two Lebesgue terms by dominated
convergence along the path, and the stochastic term in `L²` by the difference isometry, hence
almost surely along a subsequence. An identity holding for every member of the sequence therefore
holds in the limit.

## Main statements

* `LevyStochCalc.Brownian.Ito.stopped_sub` — cutting off at a stopping time is linear.
* `LevyStochCalc.Brownian.Ito.tendsto_lintegral_sq_comp_shift` — the energy of the difference of
  two shifted integrands vanishes along a pointwise-convergent sequence of shifts.
* `LevyStochCalc.Brownian.Ito.tendsto_setIntegral_stopped_sub_shift` — the Lebesgue terms
  converge along the path.
* `LevyStochCalc.Brownian.Ito.ae_eq_of_tendsto_of_forall_ae_eq` — an almost-everywhere identity
  survives an almost-everywhere limit on both sides.
* `LevyStochCalc.Brownian.Ito.tendsto_lintegral_sq_stochInt_of_tendsto_energy` — a vanishing
  energy distance between integrands gives a vanishing `L²` distance between their Itô integrals.
* `LevyStochCalc.Brownian.Ito.exists_seq_ae_tendsto_stochInt_of_tendsto_energy` — the same over
  finitely many Brownian channels, almost surely along a common subsequence.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

variable {α : Type*}

section StoppedAlgebra

variable {Ω : Type*}

end StoppedAlgebra

section LimitTransfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

end LimitTransfer

section Energy

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

end Energy

section PathIntegral

variable {Ω : Type u}

theorem _root_.solution {n : ℕ} {X : ℝ → Ω → Fin n → ℝ}
    {g : (Fin n → ℝ) → ℝ} (hgc : Continuous g) {D : Ω → ℝ → ℝ} {ω : Ω} {K : ℝ}
    (hK : ∀ (z : Fin n → ℝ) (s : ℝ), |g z| * |D ω s| ≤ K * |D ω s|)
    {σ τ : Ω → WithTop ℝ} {T : ℝ}
    {c : Ω → Fin n → ℝ} {cm : ℕ → Ω → Fin n → ℝ}
    (hlim : Filter.Tendsto (fun m => cm m ω) Filter.atTop (nhds (c ω)))
    (hint : IntegrableOn (fun s => D ω s) (Set.Ioc (0 : ℝ) T) volume)
    (hmeas : ∀ m : ℕ, AEStronglyMeasurable (fun s =>
        Probability.stopped τ (fun ω s => g (X s ω + cm m ω) * D ω s) ω s
          - Probability.stopped σ (fun ω s => g (X s ω + cm m ω) * D ω s) ω s)
      (volume.restrict (Set.Ioc (0 : ℝ) T))) :
    Filter.Tendsto (fun m => ∫ s in Set.Ioc (0 : ℝ) T,
        (Probability.stopped τ (fun ω s => g (X s ω + cm m ω) * D ω s) ω s
          - Probability.stopped σ (fun ω s => g (X s ω + cm m ω) * D ω s) ω s) ∂volume)
      Filter.atTop (nhds (∫ s in Set.Ioc (0 : ℝ) T,
        (Probability.stopped τ (fun ω s => g (X s ω + c ω) * D ω s) ω s
          - Probability.stopped σ (fun ω s => g (X s ω + c ω) * D ω s) ω s) ∂volume)) := by
  first
  | exact Prove2MeSourceProof.h_25e3d60ed503f0b298015a7e
  | apply Prove2MeSourceProof.h_25e3d60ed503f0b298015a7e <;> assumption

