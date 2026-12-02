-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.error_norm_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:28:41.42577+00:00
-- url     : https://prove2.me/submissions/07432705-4245-4f69-a3c8-6173e9ee86f1

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_34.hex_a2.Thm_UnitaryProducts_PaperProof_Spin_pauli_relations
public import Theorems.hex_43.hex_c6.Thm_UnitaryProducts_PaperProof_Spin_rounded_product_closed
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary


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
theorem _root_.solution (ω θ : ℝ) {T : ℕ} (hT : 0 < T) :
    ‖evol (family ω θ 1) (1 / 2) * (unitProduct (family ω θ) T).1 *
      evol (family ω θ 0) (-(1 / 2)) -
      evol Z (θ / 2) * evol ((ω * T) • X - θ • Z) (1 / 2)‖ =
      ‖frameError ω θ T‖ := by
  rw [rounded_product_closed _ _ hT, ← mul_sub,
    CStarRing.norm_mem_unitary_mul _ (evol_mem_unitary pauli_relations.2.2.1 (θ / 2))]
  rfl
end UnitaryProducts.PaperProof.Spin
