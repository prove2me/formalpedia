-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.hermitian_imaginary_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:25:27.704645+00:00
-- url     : https://prove2.me/submissions/8e8d7aac-0810-4089-aecb-ea3f70364916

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
theorem _root_.solution {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (s : ℝ) :
    star (A + (I * s) • 1) * (A + (I * s) • 1) = A * A + (s ^ 2 : ℝ) • 1 := by
  have ha : star A = A := hA
  simp only [star_add, star_smul, star_one, ha, Complex.star_def,
    map_mul, Complex.conj_I, Complex.conj_ofReal, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring_nf
  simp [Complex.I_sq]
end UnitaryProducts.PaperProof.Spin
