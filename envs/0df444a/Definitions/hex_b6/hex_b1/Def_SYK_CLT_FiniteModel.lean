-- Prove2me | Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
-- name    : SYK_CLT_FiniteModel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:01:35.304727+00:00
-- url     : https://prove2.me/theorems/b6b132b0-8e35-5c21-bd67-3a04af73eaeb
-- title:
--   Finite Model
-- statement:
--   Definitions and structural lemmas for Finite Model, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Theorems.hex_9a.hex_6f.Thm_SYK_normalizedHamiltonian_add
public import Theorems.hex_00.hex_71.Thm_SYK_normalizedHamiltonian_smul

set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
namespace SYK.CLT
section FiniteModel
variable {d : Type*} [Fintype d] [DecidableEq d]
@[expose] noncomputable def normalizedHamiltonianLinear (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) :
    CouplingSpace P.N P.q →L[ℝ] Matrix d d ℂ :=
  ({ toFun := normalizedHamiltonian P M
     map_add' := normalizedHamiltonian_add P M
     map_smul' := normalizedHamiltonian_smul P M } :
      CouplingSpace P.N P.q →ₗ[ℝ] Matrix d d ℂ).toContinuousLinearMap
@[expose] noncomputable def partitionFunction (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (z : ℂ)
    (g : CouplingSpace P.N P.q) : ℂ :=
  normalizedTrace (gibbsOperator z (normalizedHamiltonian P M g))
@[expose] noncomputable def realPartitionFunction (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (β : ℝ)
    (g : CouplingSpace P.N P.q) : ℝ :=
  (partitionFunction P M (β : ℂ) g).re
end FiniteModel
end SYK.CLT


