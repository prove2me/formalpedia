-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.spectrum_pair_of_trace_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:46:37.463157+00:00
-- url     : https://prove2.me/submissions/4ab5baf9-48a2-48eb-ae5d-60595b7584e3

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
theorem _root_.solution (A : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ)
    (ht : Matrix.trace A = 0) (hd : Matrix.det A = -r ^ 2) :
    spectrum ℂ A = {r, -r} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two, ht, hd]
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
    zero_mul, sub_zero, ← sub_eq_add_neg, sub_eq_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff, sq_eq_sq_iff_eq_or_eq_neg]
end UnitaryProducts.PaperProof.Spin
