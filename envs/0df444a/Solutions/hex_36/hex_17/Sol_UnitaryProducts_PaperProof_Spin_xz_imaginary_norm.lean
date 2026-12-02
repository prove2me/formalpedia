-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.xz_imaginary_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:26:38.346653+00:00
-- url     : https://prove2.me/submissions/916f8375-75b0-41b3-ac47-661ae4fbf24e

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_cd.hex_2f.Thm_UnitaryProducts_PaperProof_Spin_xz_relations
public import Theorems.hex_45.hex_4a.Thm_UnitaryProducts_PaperProof_Spin_xz_square_norm
public import Theorems.hex_07.hex_15.Thm_UnitaryProducts_PaperProof_Spin_hermitian_imaginary_square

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
theorem _root_.solution (a b s : ℝ) :
    ‖xz a b + (I * s) • 1‖ = Real.sqrt (‖xz a b‖ ^ 2 + s ^ 2) := by
  have hh := congrArg norm (hermitian_imaginary_square (xz_relations a b).1 s)
  rw [xz_square_norm, ← add_smul, CStarRing.norm_star_mul_self,
    norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hh
  rw [← hh, ← pow_two, Real.sqrt_sq (norm_nonneg _)]
end UnitaryProducts.PaperProof.Spin
