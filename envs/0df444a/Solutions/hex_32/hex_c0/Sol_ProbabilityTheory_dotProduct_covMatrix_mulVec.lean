-- Prove2me | solution 1 for ProbabilityTheory.dotProduct_covMatrix_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:27:25.617738+00:00
-- url     : https://prove2.me/submissions/07687d8c-25bb-4ae7-b40b-d0827f44de61

import Theorems.hex_5b.hex_6f.Thm_ProbabilityTheory_covMatrix_mulVec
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

theorem solution (x y : Fin (Module.finrank ℝ E) → ℝ) :
    x ⬝ᵥ (covMatrix μ).mulVec y =
      covarianceBilin μ (∑ j, x j • stdOrthonormalBasis ℝ E j)
        (∑ j, y j • stdOrthonormalBasis ℝ E j) := by
  simp_rw [covMatrix, LinearMap.BilinForm.dotProduct_toMatrix_mulVec,
    Module.Basis.equivFun_symm_apply, OrthonormalBasis.coe_toBasis]
  simp
