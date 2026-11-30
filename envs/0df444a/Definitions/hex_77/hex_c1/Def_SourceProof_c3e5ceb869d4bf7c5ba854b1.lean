-- Prove2me | Definitions.hex_77.hex_c1.Def_SourceProof_c3e5ceb869d4bf7c5ba854b1
-- name    : SourceProof_c3e5ceb869d4bf7c5ba854b1
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:01:59.596026+00:00
-- url     : https://prove2.me/theorems/77c14180-8a58-4ca7-8264-b2957f9a6b33
-- title:
--   Source proof: is Kolmogorov Process pre Brownian
-- statement:
--   This module preserves the source proof of is Kolmogorov Process pre Brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L394-L423

import Definitions.hex_c1.hex_d7.Def_SourceProof_6ac8da356f75f8c0341fb491
import Definitions.hex_1a.hex_ae.Def_SourceProof_75de1a4ad84998f16dc51f8a
import Definitions.hex_e2.hex_85.Def_SourceProof_a20f53b0674a2b0b26ea6518
import Definitions.hex_6f.hex_f9.Def_SourceProof_d061a447c2463f779715114f

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/

@[expose] public section

open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

theorem _root_.Prove2MeSourceProof.h_c3e5ceb869d4bf7c5ba854b1 {n : ℕ} (hn : 0 < n) :
    IsKolmogorovProcess preBrownian gaussianLimit (2 * n) n
      (Nat.doubleFactorial (2 * n - 1)) := by
  constructor
  · intro s t
    rw [← BorelSpace.measurable_eq]
    fun_prop
  rotate_left
  · positivity
  · positivity
  refine fun s t ↦ Eq.le ?_
  norm_cast
  simp_rw [edist_dist, Real.dist_eq]
  change ∫⁻ ω, (fun x ↦ (ENNReal.ofReal |x|) ^ (2 * n))
    ((ProbabilityTheory.preBrownian s - ProbabilityTheory.preBrownian t) ω) ∂_ = _
  rw [(_root_.Prove2MeSourceProof.h_d061a447c2463f779715114f s t).lintegral_comp (f := fun x ↦ (ENNReal.ofReal |x|) ^ (2 * n))
    (by fun_prop)]
  simp_rw [← fun x ↦ ENNReal.ofReal_pow (abs_nonneg x)]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [pow_abs_two_mul]
    rw [← _root_.Prove2MeSourceProof.h_a20f53b0674a2b0b26ea6518 _ (by simp), ← NNReal.sq_sqrt (nndist _ _),
    _root_.Prove2MeSourceProof.h_75de1a4ad84998f16dc51f8a, ENNReal.ofReal_mul (by positivity), mul_comm]
    norm_cast
    congr
    rw [pow_mul, NNReal.sq_sqrt, ← ENNReal.ofReal_pow dist_nonneg]
    simp only [NNReal.coe_pow, coe_nndist, dist_nonneg, ENNReal.ofReal_pow]
  · simp_rw [← Real.norm_eq_abs]
    apply MemLp.integrable_norm_pow'
    exact IsGaussian.memLp_id _ _ (ENNReal.natCast_ne_top (2 * n))
  · exact ae_of_all _ fun _ ↦ by positivity
-- for blueprint

section Measure

end Measure

end ProbabilityTheory


