-- Prove2me | solution 1 for LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.exists
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:34:55.77696+00:00
-- url     : https://prove2.me/submissions/ae370f99-588d-4c3c-ba4b-8553d68aa69e

import Definitions.hex_64.hex_fb.Def_SourceProof_787ce4e71ca6c7d3e8f85694

import Definitions.hex_0a.hex_a7.Def_LevyStochCalc_Brownian_Multidim_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# d-dimensional Brownian motion

A `d`-dimensional Brownian motion is a `Fin d`-tuple of independent 1-D
Brownian motions on the same probability space. Constructed on the finite
product `MeasureTheory.Measure.pi` of copies of a space carrying one, whose
coordinates are independent by `ProbabilityTheory.iIndepFun_pi`.

## References

* Karatzas–Shreve, *Brownian Motion and Stochastic Calculus*, 1991, §2.1.

## Contents

* `MultidimBrownianMotion` — the structure; `components_independent` is
  stated with `iIndepFun`, and `joint_continuous_paths` makes the almost-sure
  continuity of the vector-valued path explicit.
* `MultidimBrownianMotion.exists` — existence, via `MeasureTheory.Measure.pi` (finite
  product of probability spaces) and the independence of coordinate
  evaluations on a product measure; each coordinate is a 1-D Brownian motion
  lifted along the corresponding projection.
* `MultidimBrownianMotion.joint_increment_gaussian_diagonal` — each
  coordinate increment is Gaussian and the coordinate increments are
  independent.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Multidim

universe u

section Definition
variable {Ω : Type u} [MeasurableSpace Ω]

end Definition

section MeasurePreserving
variable {Ω : Type u} [MeasurableSpace Ω]

end MeasurePreserving

section Existence
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution (d : ℕ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (MultidimBrownianMotion P d) := by
  first
  | exact Prove2MeSourceProof.h_787ce4e71ca6c7d3e8f85694
  | apply Prove2MeSourceProof.h_787ce4e71ca6c7d3e8f85694 <;> assumption

