-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.xz_angle_relations
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:39:43.105332+00:00
-- url     : https://prove2.me/submissions/8b20e255-b256-421a-8d4e-81007d7315b7

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_cd.hex_2f.Thm_UnitaryProducts_PaperProof_Spin_xz_relations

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
theorem _root_.solution (α : ℝ) :
    (xz (Real.cos α) (-Real.sin α)).IsHermitian ∧
    xz (Real.cos α) (-Real.sin α) * xz (Real.cos α) (-Real.sin α) = 1 := by
  refine ⟨(xz_relations _ _).1, ?_⟩
  rw [(xz_relations _ _).2, neg_sq, Real.cos_sq_add_sin_sq, one_smul]
end UnitaryProducts.PaperProof.Spin
