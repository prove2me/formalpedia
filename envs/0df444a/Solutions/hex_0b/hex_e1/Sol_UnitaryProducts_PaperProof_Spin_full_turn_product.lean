-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:28:36.783805+00:00
-- url     : https://prove2.me/submissions/53d7c0a0-5ddd-4744-91be-8f6dbadcc915

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_43.hex_c6.Thm_UnitaryProducts_PaperProof_Spin_rounded_product_closed
public import Theorems.hex_2c.hex_ae.Thm_UnitaryProducts_PaperProof_Spin_full_turn_step
public import Theorems.hex_06.hex_48.Thm_UnitaryProducts_PaperProof_Spin_evol_nat_mul
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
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
theorem _root_.solution (θ : ℝ) {T : ℕ} (hT : 0 < T) :
    evol (family (2 * π) θ 1) (1 / 2) * (unitProduct (family (2 * π) θ) T).1 *
      evol (family (2 * π) θ 0) (-(1 / 2)) =
      ((-1 : ℂ) ^ T) • evol Z θ := by
  rw [rounded_product_closed _ _ hT, full_turn_step, neg_pow]
  have hp : (evol Z (θ / (2 * T))) ^ T = evol Z (θ / 2) := by
    rw [← evol_nat_mul]
    congr 1
    have htr : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
  rw [hp]
  have hscalar : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ^ T = ((-1 : ℂ) ^ T) • 1 := by
    rw [show (-1 : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • 1 by simp,
      smul_pow, one_pow]
  rw [hscalar, smul_mul_assoc, one_mul, mul_smul_comm, ← evol_add]
  congr 2
  ring
end UnitaryProducts.PaperProof.Spin
