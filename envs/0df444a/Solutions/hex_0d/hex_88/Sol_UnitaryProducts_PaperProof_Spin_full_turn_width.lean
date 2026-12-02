-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:11.51978+00:00
-- url     : https://prove2.me/submissions/65572e88-1e57-464c-b1aa-ca8944142bd1

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_9d.hex_89.Def_UnitaryProducts_PaperProof_SpinConsequences
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Complex Real Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
open UnitaryProducts.PaperProof.Spin
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (θ s : ℝ) (i j : Fin 2) :
    |(family_hermitian (2 * π) θ s).eigenvalues i -
      (family_hermitian (2 * π) θ s).eigenvalues j| ≤ 2 * π := by
  have haxis : ‖axis (θ * s)‖ = 1 := by
    have hh := congrArg norm (axis_relations (θ * s)).2
    rw [(axis_relations (θ * s)).1.isSelfAdjoint.norm_mul_self, norm_one] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hh)
  have hnorm : ‖family (2 * π) θ s‖ = π := by
    rw [family, norm_smul, haxis, mul_one, Real.norm_eq_abs]
    rw [show 2 * π / 2 = π by ring, abs_of_pos pi_pos]
  have hbound (k : Fin 2) : |(family_hermitian (2 * π) θ s).eigenvalues k| ≤ π := by
    have h := spectrum.norm_le_norm_of_mem
      ((family_hermitian (2 * π) θ s).eigenvalues_mem_spectrum_real k)
    simpa only [Real.norm_eq_abs, hnorm] using h
  exact (abs_sub _ _).trans (by linarith [hbound i, hbound j])
end UnitaryProducts.PaperProof.Spin
