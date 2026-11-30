-- Prove2me | Definitions.hex_64.hex_ec.Def_SourceProof_582738e17a9391d521e60efa
-- name    : SourceProof_582738e17a9391d521e60efa
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:28:41.577926+00:00
-- url     : https://prove2.me/theorems/64ecf226-6da5-5554-a9a7-264addbb9539
-- title:
--   Source proof: is Projective Measure Family gaussian Projective Family
-- statement:
--   This module preserves the source proof of is Projective Measure Family gaussian Projective Family in the Projective Limit development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L160-L172

import Definitions.hex_b9.hex_4d.Def_BrownianMotion_Gaussian_ProjectiveLimit_F001
import Definitions.hex_be.hex_d6.Def_SourceProof_9bcdb2d04a6b7ab1cd69041c
import Definitions.hex_c2.hex_ed.Def_SourceProof_ba1aa8bb37ed23a1386fc2b1

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pre-Brownian motion as a projective limit

-/

@[expose] public section

open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

end L2

namespace ProbabilityTheory

variable {ι : Type*} {d : ℕ}

variable [DecidableEq ι]

theorem _root_.Prove2MeSourceProof.h_582738e17a9391d521e60efa :
    IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) gaussianProjectiveFamily := by
  intro I J hJI
  nth_rw 2 [ProbabilityTheory.gaussianProjectiveFamily]
  rw [Measure.map_map]
  · have : (Finset.restrict₂ (π := fun _ ↦ ℝ) hJI ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
        (MeasurableEquiv.toLp 2 (J → ℝ)).symm ∘ (EuclideanSpace.restrict₂ hJI) := by
      ext; simp
    rw [this, ((_root_.Prove2MeSourceProof.h_9bcdb2d04a6b7ab1cd69041c J).comp
      (measurePreserving_restrict₂_multivariateGaussian
        (_root_.Prove2MeSourceProof.h_ba1aa8bb37ed23a1386fc2b1 I) hJI)).map_eq]
  · exact Finset.measurable_restrict₂ _ -- fun_prop fails
  · fun_prop
end ProbabilityTheory


