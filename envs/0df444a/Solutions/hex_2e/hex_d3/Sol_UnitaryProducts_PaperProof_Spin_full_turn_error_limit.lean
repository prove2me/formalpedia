-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_error_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:29:34.155169+00:00
-- url     : https://prove2.me/submissions/812fa797-3374-42fe-9a98-ffae0e1af5cf

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_34.hex_a2.Thm_UnitaryProducts_PaperProof_Spin_pauli_relations
public import Theorems.hex_1d.hex_9f.Thm_UnitaryProducts_PaperProof_Spin_involution_distance
public import Theorems.hex_0b.hex_e1.Thm_UnitaryProducts_PaperProof_Spin_full_turn_product
public import Theorems.hex_9d.hex_07.Thm_UnitaryProducts_PaperProof_Spin_full_turn_residual_limit
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary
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
theorem _root_.solution (θ : ℝ) :
    Tendsto (fun T : ℕ ↦
      ‖evol (family (2 * π) θ 1) (1 / 2) * (unitProduct (family (2 * π) θ) T).1 *
        evol (family (2 * π) θ 0) (-(1 / 2)) -
        evol Z (θ / 2) * evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2)‖)
      atTop (𝓝 (2 * |Real.sin (θ / 4)|)) := by
  let R := evol Z (θ / 2)
  let F := evol Z θ
  have hdist : ‖F - R‖ = 2 * |Real.sin (θ / 4)| := by
    rw [involution_distance pauli_relations.2.2.1 pauli_relations.2.2.2.2.2.1]
    congr 3
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun T : ℕ ↦ ‖evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2) -
      ((-1 : ℂ) ^ T) • 1‖) ?_ (full_turn_residual_limit θ)
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [full_turn_product θ (by omega)]
  let c : ℂ := (-1) ^ T
  let E := evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2)
  have hc : ‖c‖ = 1 := by simp [c]
  have hnorm : ‖c • (F - R)‖ = 2 * |Real.sin (θ / 4)| := by
    rw [norm_smul, hc, one_mul, hdist]
  have hbound := abs_norm_sub_norm_le (c • F - R * E) (c • (F - R))
  have heq : c • F - R * E - c • (F - R) = -(R * (E - c • 1)) := by
    simp only [smul_sub, mul_sub, mul_smul_comm, mul_one]
    abel
  rw [hnorm, heq, norm_neg, CStarRing.norm_mem_unitary_mul _
    (evol_mem_unitary pauli_relations.2.2.1 (θ / 2))] at hbound
  simpa only [Real.norm_eq_abs] using hbound
end UnitaryProducts.PaperProof.Spin
