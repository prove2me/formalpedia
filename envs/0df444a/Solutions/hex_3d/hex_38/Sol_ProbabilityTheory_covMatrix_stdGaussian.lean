-- Prove2me | solution 1 for ProbabilityTheory.covMatrix_stdGaussian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:42:52.835385+00:00
-- url     : https://prove2.me/submissions/34f078cd-bc9f-4c5d-9ea2-c6f4c513c410

import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Theorems.hex_65.hex_c2.Thm_ContinuousBilinForm_inner_toMatrix_eq_one


  
                                                     
                                                                   
                     
  

open MeasureTheory ProbabilityTheory Filter Matrix NormedSpace WithLp
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
  {d : ℕ}

variable [BorelSpace E]
theorem solution : covMatrix (stdGaussian E) = 1 := by
  rw [covMatrix, covarianceBilin_stdGaussian]
  exact ContinuousBilinForm.inner_toMatrix_eq_one (stdOrthonormalBasis ℝ E)
