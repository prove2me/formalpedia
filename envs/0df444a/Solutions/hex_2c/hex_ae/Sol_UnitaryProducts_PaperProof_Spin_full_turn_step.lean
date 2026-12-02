-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:22:43.870881+00:00
-- url     : https://prove2.me/submissions/dccc84e5-83ea-4f2a-9c7c-0854e6e1b6ba

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_34.hex_a2.Thm_UnitaryProducts_PaperProof_Spin_pauli_relations
public import Theorems.hex_a9.hex_94.Thm_UnitaryProducts_PaperProof_Spin_evol_involution
public import Theorems.hex_6d.hex_c2.Thm_UnitaryProducts_PaperProof_Spin_step_closed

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
theorem _root_.solution (ε : ℝ) : step (2 * π) ε = -evol Z ε := by
  rw [step_closed, show 2 * π / 2 = π by ring, Real.cos_pi, Real.sin_pi,
    evol_involution pauli_relations.2.2.1 pauli_relations.2.2.2.2.2.1]
  module
end UnitaryProducts.PaperProof.Spin
