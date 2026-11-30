-- Prove2me | solution 1 for ProbabilityTheory.covMatrix_map
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:35:18.275262+00:00
-- url     : https://prove2.me/submissions/248ed21b-ea10-40af-b43f-453135fabfb6

import Theorems.hex_8f.hex_fc.Thm_ProbabilityTheory_covMatrix_apply_BM8fd8dc52
import Theorems.hex_30.hex_0c.Thm_ProbabilityTheory_covarianceBilin_eq_dotProduct_covMatrix_mulVec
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

theorem solution {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    [IsFiniteMeasure μ] (h : MemLp id 2 μ) (L : E →L[ℝ] F) (i j : Fin (Module.finrank ℝ F)) :
    covMatrix (μ.map L) i j =
      (stdOrthonormalBasis ℝ E).repr (L.adjoint (stdOrthonormalBasis ℝ F i)) ⬝ᵥ ((covMatrix μ) *ᵥ
        (stdOrthonormalBasis ℝ E).repr (L.adjoint (stdOrthonormalBasis ℝ F j))) := by
  rw [ProbabilityTheory.covMatrix_apply_BM8fd8dc52, covarianceBilin_map h, covarianceBilin_eq_dotProduct_covMatrix_mulVec]
