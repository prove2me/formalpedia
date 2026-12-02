-- Prove2me | solution 1 for UmegakiDPI.tendsto_lam_log_lam_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:55:11.635465+00:00
-- url     : https://prove2.me/submissions/86df7acb-57d1-4a11-bea2-ee123f7fe960

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
import Theorems.hex_b3.hex_aa.Thm_UmegakiDPI_tendsto_uloglu
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace UmegakiDPI
theorem _root_.solution {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun lam : ℝ => lam * Real.log (lam * c)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hu : Filter.Tendsto (fun lam : ℝ => lam * c) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using ((continuous_mul_const c).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact mul_pos hlam hc
  have hcomp := (tendsto_uloglu.comp hu).const_mul (c⁻¹)
  simp only [mul_zero] at hcomp
  refine hcomp.congr fun lam => ?_
  simp only [Function.comp_apply]
  field_simp
end UmegakiDPI
