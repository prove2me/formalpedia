-- Prove2me | Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
-- name    : SYK_SuperConcentration_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:06:57.901785+00:00
-- url     : https://prove2.me/theorems/76ec1435-eb70-5c7c-aca8-9025edd7ee67
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
namespace SYK
open GaussianConcentration
noncomputable def logPartition
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (J : CouplingSpace P.N P.q) : ℝ :=
  Real.log
    (partitionFunction (β : ℂ)
      (normalizedHamiltonian P M J)).re
noncomputable def exactLipschitzSq (P : Params) (β : NNReal) : ℝ :=
  ((β : ℝ) * couplingScale P) ^ 2 *
    ((Nat.choose P.N (P.q - 1) : ℝ) / (P.q : ℝ))
noncomputable def logPartitionLipschitzConstant
    (P : Params) (β : NNReal) : ℝ≥0 :=
  Real.toNNReal (|(β : ℝ)| / Real.sqrt (P.q : ℝ))
end SYK


