-- Prove2me | solution 1 for BookProof.FourierMultiplierEsa.firstOrderOp_essentiallySelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T07:15:18.37073+00:00
-- url     : https://prove2.me/submissions/40943cbc-a85c-439f-bc45-dbd15d483afc

-- Generated from ChapterFourierMultiplierEsa.lean — solution of BookProof.FourierMultiplierEsa.firstOrderOp_essentiallySelfAdjoint
import Mathlib
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Theorems.hex_72.hex_e6.Thm_BookProof_FourierMultiplierEsa_essentiallySelfAdjointOn_of_real_symbol
import Theorems.hex_f7.hex_f8.Thm_BookProof_FourierMultiplierEsa_fourier_firstOrderOp_apply
import Theorems.hex_10.hex_9b.Thm_BookProof_FourierMultiplierEsa_contDiff_foSymbolFn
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
theorem solution (c : ι → ℝ) (w : ι → V) :
    BookProof.FarisLavine.EssentiallySelfAdjointOn (schwartzDomain V)
      (opL2 (firstOrderOp c w)) :=
  essentiallySelfAdjointOn_of_real_symbol _ _ (fourier_firstOrderOp_apply c w)
      (contDiff_foSymbolFn c w)
