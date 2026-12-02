-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.pauli_relations
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:38:04.130829+00:00
-- url     : https://prove2.me/submissions/db3fea9c-e621-4f93-a902-23ca5731d122

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution :
    X.IsHermitian ∧ Y.IsHermitian ∧ Z.IsHermitian ∧
    X * X = 1 ∧ Y * Y = 1 ∧ Z * Z = 1 ∧
    X * Z + Z * X = 0 ∧ X * Z * X = -Z := by
  repeat' constructor
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    simp [X, Y, Z, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_I]
end UnitaryProducts.PaperProof.Spin
