-- Prove2me | Definitions.hex_bf.hex_28.Def_SourceProof_e31283d7cddfccef1fc25162
-- name    : SourceProof_e31283d7cddfccef1fc25162
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:13:09.872589+00:00
-- url     : https://prove2.me/theorems/bf288be7-48a3-535c-bb2b-123299e281e4
-- title:
--   Source proof: has Law restrict
-- statement:
--   This module preserves the source proof of has Law restrict in the Projective Limit development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L192-L196

import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Definitions.hex_7d.hex_6d.Def_BrownianMotion_P2MCompat_Mathlib_MeasureTheory_Constructions_KolmogorovExtension_F001
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.NNReal.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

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

theorem _root_.Prove2MeSourceProof.h_e31283d7cddfccef1fc25162 {ι : Type*} {X : ι → Type*}
    {mX : ∀ i, MeasurableSpace (X i)} {μ : Measure (Π i, X i)}
    {P : (I : Finset ι) → Measure (Π i : I, X i)} (h : IsProjectiveLimit μ P) {I : Finset ι} :
    HasLaw I.restrict (P I) μ where
  map_eq := h I
end ProbabilityTheory


