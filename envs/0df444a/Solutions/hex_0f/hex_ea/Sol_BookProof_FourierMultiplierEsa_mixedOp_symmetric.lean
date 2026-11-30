-- Prove2me | solution 1 for BookProof.FourierMultiplierEsa.mixedOp_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T07:16:21.467721+00:00
-- url     : https://prove2.me/submissions/577c7a05-7ad4-4e4c-9e98-1700acfe8fec

-- Generated from ChapterFourierMultiplierEsa.lean — solution of BookProof.FourierMultiplierEsa.mixedOp_symmetric
import Mathlib
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Theorems.hex_a0.hex_92.Thm_BookProof_FourierMultiplierEsa_symmetricOn_of_real_symbol
import Theorems.hex_91.hex_59.Thm_BookProof_FourierMultiplierEsa_fourier_mixedOp_apply
open BookProof.FourierMultiplierEsa




open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 1000000 in
theorem solution (a c : ι → ℝ) (w : ι → V) (κ : ℝ) :
    BookProof.FarisLavine.SymmetricOn (schwartzDomain V) (opL2 (mixedOp a c w κ)) := symmetricOn_of_real_symbol _ _ (fourier_mixedOp_apply a c w κ)
