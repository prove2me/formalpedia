-- Prove2me | Definitions.hex_ca.hex_bc.Def_SYK_SuperConcentration_DensityMatrix
-- name    : SYK_SuperConcentration_DensityMatrix
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:04:05.141514+00:00
-- url     : https://prove2.me/theorems/cabc16ae-b5a7-55af-a9fa-4f09f4af3025
-- title:
--   Density Matrix
-- statement:
--   Definitions and structural lemmas for Density Matrix, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/DensityMatrix.lean

module
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Matrix.Normed
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped Matrix.Norms.Operator
namespace SYK
section AnticommutingFamily
variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
end AnticommutingFamily
end SYK


