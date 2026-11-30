-- Prove2me | solution 1 for BookProof.MixedLinearEsa.mixedLinearOp_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:59:22.551614+00:00
-- url     : https://prove2.me/submissions/b08a7368-7921-4008-979d-e4625438deea

-- Generated from ChapterMixedLinearEsa.lean — solution of BookProof.MixedLinearEsa.mixedLinearOp_symmetric
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
import Theorems.hex_20.hex_7a.Thm_BookProof_MixedLinearEsa_posOp_symmetric
import Theorems.hex_48.hex_6f.Thm_BookProof_MixedLinearEsa_opL2_add
import Theorems.hex_bf.hex_3b.Thm_BookProof_FourierMultiplierEsa_fourier_momentumOp_apply
import Theorems.hex_a0.hex_92.Thm_BookProof_FourierMultiplierEsa_symmetricOn_of_real_symbol
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.MixedLinearEsa




open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa BookProof.FarisLavine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 1000000 in
theorem solution (b m : V) :
    SymmetricOn (schwartzDomain V) (opL2 (mixedLinearOp b m)) := by

  have hmom : SymmetricOn (schwartzDomain V) (opL2 (momentumOp m)) :=
    symmetricOn_of_real_symbol (momentumOp m) (fun x => 2 * Real.pi * (inner ℝ x m))
      (fun f x => by simpa using fourier_momentumOp_apply f m x)
  rw [mixedLinearOp, opL2_add]
  intro x y
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, posOp_symmetric b x y,
    hmom x y]
