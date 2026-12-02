-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.phase_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:23:40.936301+00:00
-- url     : https://prove2.me/submissions/d92403c9-94c5-4f18-b320-9db0df4974fe

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin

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
theorem _root_.solution (r t : ℝ) :
    ‖Complex.exp (I * (r : ℂ)) - Complex.exp (I * (t : ℂ))‖ =
      2 * |Real.sin ((r - t) / 2)| := by
  have hfactor : Complex.exp (I * (r : ℂ)) - Complex.exp (I * (t : ℂ)) =
      Complex.exp (I * (t : ℂ)) * (Complex.exp (I * ((r - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul, mul_comm I (t : ℂ), Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.norm_exp_I_mul_ofReal_sub_one]
  norm_num only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
end UnitaryProducts.PaperProof.Spin
