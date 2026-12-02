-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tendsto_average_of_continuousAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:45:15.962178+00:00
-- url     : https://prove2.me/submissions/2d05b23c-4d68-4b24-9307-6ab65c987085

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {g : ℝ → ℝ → ℝ} {a L : ℝ}
    (hcont : Filter.Tendsto (fun p : ℝ × ℝ => g p.1 p.2) (𝓝 (a, a)) (𝓝 L))
    (hint : ∀ α : ℝ, IntervalIntegrable (g α) volume a α) :
    Filter.Tendsto (fun α => (α - a)⁻¹ * ∫ s in a..α, g α s) (𝓝[≠] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.tendsto_nhds_nhds] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro α hα hdist
  have hαa : α - a ≠ 0 := sub_ne_zero.mpr hα
  have hsplit : ∫ s in a..α, g α s
      = (∫ s in a..α, (g α s - L)) + (α - a) * L := by
    rw [intervalIntegral.integral_sub (hint α) (continuous_const.intervalIntegrable a α),
        intervalIntegral.integral_const, smul_eq_mul]; ring
  have hbound : ∀ s ∈ Set.uIoc a α, ‖g α s - L‖ ≤ ε / 2 := by
    intro s hs
    have hs_dist : |s - a| ≤ |α - a| := by
      rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
    have hp_dist : dist (α, s) (a, a) < δ := by
      rw [Prod.dist_eq]; simp only [max_lt_iff, Real.dist_eq]
      exact ⟨hdist, lt_of_le_of_lt hs_dist (by rwa [Real.dist_eq] at hdist)⟩
    have hb := hball hp_dist
    rw [Real.dist_eq] at hb
    exact le_of_lt hb
  have hint_bound : ‖∫ s in a..α, (g α s - L)‖ ≤ (ε / 2) * |α - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hval : (α - a)⁻¹ * (∫ s in a..α, g α s) - L
      = (α - a)⁻¹ * (∫ s in a..α, (g α s - L)) := by
    rw [hsplit]; field_simp; ring
  rw [Real.dist_eq, hval, abs_mul, abs_inv]
  have hpos : (0 : ℝ) < |α - a| := abs_pos.mpr hαa
  calc |α - a|⁻¹ * |∫ s in a..α, (g α s - L)|
      ≤ |α - a|⁻¹ * ((ε / 2) * |α - a|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rwa [← Real.norm_eq_abs]
    _ = ε / 2 := by field_simp
    _ < ε := by linarith
end SandwichedRenyiRelativeEntropy
