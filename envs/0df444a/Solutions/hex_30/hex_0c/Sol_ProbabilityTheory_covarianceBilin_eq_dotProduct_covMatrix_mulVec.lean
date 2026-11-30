-- Prove2me | solution 1 for ProbabilityTheory.covarianceBilin_eq_dotProduct_covMatrix_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:45:05.558125+00:00
-- url     : https://prove2.me/submissions/f65707c3-b9b2-4e09-bbcf-c9ddfadd42a0

import Theorems.hex_22.hex_e1.Thm_ContinuousBilinForm_apply_eq_dotProduct_toMatrix_mulVec
import Theorems.hex_32.hex_c0.Thm_ProbabilityTheory_dotProduct_covMatrix_mulVec
import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002
import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covariance matrix

-/


open MeasureTheory InnerProductSpace NormedSpace WithLp
open scoped ENNReal NNReal Matrix

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

variable [FiniteDimensional ℝ E]

theorem solution (x y : E) :
    covarianceBilin μ x y =
      ((stdOrthonormalBasis ℝ E).repr x) ⬝ᵥ
        ((covMatrix μ).mulVec ((stdOrthonormalBasis ℝ E).repr y)) := by
  rw [ContinuousBilinForm.apply_eq_dotProduct_toMatrix_mulVec _ (stdOrthonormalBasis ℝ E).toBasis]
  rfl
