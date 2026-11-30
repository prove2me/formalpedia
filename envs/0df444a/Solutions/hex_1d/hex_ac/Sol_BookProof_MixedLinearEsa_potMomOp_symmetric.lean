-- Prove2me | solution 1 for BookProof.MixedLinearEsa.potMomOp_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:03:44.811448+00:00
-- url     : https://prove2.me/submissions/731d0af5-2116-455c-90b6-151be597661f

-- Generated from ChapterMixedLinearEsa.lean — solution of BookProof.MixedLinearEsa.potMomOp_symmetric
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
import Theorems.hex_48.hex_6f.Thm_BookProof_MixedLinearEsa_opL2_add
import Theorems.hex_bf.hex_3b.Thm_BookProof_FourierMultiplierEsa_fourier_momentumOp_apply
import Theorems.hex_a0.hex_92.Thm_BookProof_FourierMultiplierEsa_symmetricOn_of_real_symbol
import Theorems.hex_06.hex_eb.Thm_BookProof_StrichartzWave_potentialOp_symmetric
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_05.hex_65.Def_ChapterWaveUnboundedPotential
open BookProof.MixedLinearEsa




open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa BookProof.FarisLavine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 1000000 in
theorem solution (W : V → ℝ) (hW : Function.HasTemperateGrowth W) (m : V) :
    SymmetricOn (schwartzDomain V) (opL2 (potMomOp W m)) := by

  have hmom : SymmetricOn (schwartzDomain V) (opL2 (momentumOp m)) :=
    symmetricOn_of_real_symbol (momentumOp m) (fun x => 2 * Real.pi * (inner ℝ x m))
      (fun f x => by simpa using fourier_momentumOp_apply f m x)
  rw [potMomOp, opL2_add]
  intro x y
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right,
    potentialOp_symmetric W hW x y, hmom x y]
