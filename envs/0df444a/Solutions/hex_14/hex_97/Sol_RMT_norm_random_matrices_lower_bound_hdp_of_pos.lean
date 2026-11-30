-- Prove2me | solution 1 for RMT.norm_random_matrices_lower_bound_hdp_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:50.651414+00:00
-- url     : https://prove2.me/submissions/ecd3bbb5-a5e9-421b-8b31-db0ae3c429fd

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_8a.hex_d8.Thm_RMT_matrixColumnVector_randomMatrix_eq_randomVector
import Theorems.hex_bb.hex_4f.Thm_RMT_matrixRowVector_randomMatrix_eq_randomVector
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_28.hex_57.Thm_RMT_entry_hasSubgaussianMGF_two_mul_max
import Theorems.hex_4f.hex_d3.Thm_RMT_norm_matrixColumnVector_le_matrixOperatorNorm
import Theorems.hex_e8.hex_9e.Thm_RMT_norm_matrixRowVector_le_matrixOperatorNorm
import Theorems.hex_ac.hex_1c.Thm_RMT_randomVectorLowerTailConstant_pos
import Theorems.hex_43.hex_16.Thm_RMT_HasIndependentMeanZeroSubGaussianUpperTriangle_finite_psi2
import Theorems.hex_36.hex_2c.Thm_RMT_randomVector_norm_lower_tail_of_subgaussian_mgf_bound
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    norm_random_matrices_lower_bound_hdp A μ := by
  intro hA
  refine ⟨randomVectorLowerTailConstant / 4,
    div_pos randomVectorLowerTailConstant_pos (by norm_num), ?_⟩
  intro K hK_def hK t ht
  have hentry :
      ∀ i j, HasSubgaussianMGF (A i j) ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ :=
    fun i j => entry_hasSubgaussianMGF_two_mul_max hK_def hK hA.finite_psi2 i j
  by_cases hmn : m ≤ n
  · let i0 : Fin m := ⟨0, hm⟩
    have hrow_indep : iIndepFun (fun j : Fin n => A i0 j) μ := by
      exact hA.independent.precomp (g := fun j : Fin n => (i0, j)) (by
        intro j₁ j₂ h
        simpa using congrArg Prod.snd h)
    have hrow_tail :=
      randomVector_norm_lower_tail_of_subgaussian_mgf_bound (μ := μ) (n := n) hn
        (X := fun j : Fin n => A i0 j) (K := K) hK hrow_indep
        (fun j => hentry i0 j) (fun j => hA.second_moment_one i0 j)
        (t / 2) (by linarith)
    have hsqrt_le : √(m : ℝ) ≤ √(n : ℝ) := by
      exact sqrt_le_sqrt (by exact_mod_cast hmn)
    have hthreshold :
        (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤ √(n : ℝ) - t / 2 := by
      linarith
    have hsubset :
        {ω | √(n : ℝ) - t / 2 ≤
          ‖HansonWright.randomVector (fun j : Fin n => A i0 j) ω‖} ⊆
        {ω |
          (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤
            matrixOperatorNorm (randomMatrix A ω)} := by
      intro ω hω
      have hrow_le := norm_matrixRowVector_le_matrixOperatorNorm (randomMatrix A ω) i0
      calc
        (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤ √(n : ℝ) - t / 2 := hthreshold
        _ ≤ ‖HansonWright.randomVector (fun j : Fin n => A i0 j) ω‖ := hω
        _ = ‖matrixRowVector (randomMatrix A ω) i0‖ := by
              rw [matrixRowVector_randomMatrix_eq_randomVector]
        _ ≤ matrixOperatorNorm (randomMatrix A ω) := hrow_le
    have hmono :
        (μ {ω | √(n : ℝ) - t / 2 ≤
          ‖HansonWright.randomVector (fun j : Fin n => A i0 j) ω‖}).toReal ≤
        (μ {ω |
          (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤
            matrixOperatorNorm (randomMatrix A ω)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset)
    calc
      (μ {ω |
          (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤
            matrixOperatorNorm (randomMatrix A ω)}).toReal
          ≥ (μ {ω | √(n : ℝ) - t / 2 ≤
              ‖HansonWright.randomVector (fun j : Fin n => A i0 j) ω‖}).toReal := hmono
      _ ≥ 1 - 2 *
            exp (-(randomVectorLowerTailConstant * (t / 2) ^ 2 / K ^ 4)) := hrow_tail
      _ = 1 - 2 * exp (-((randomVectorLowerTailConstant / 4) * t ^ 2 / K ^ 4)) := by
            ring_nf
  · have hnm : n ≤ m := le_of_lt (Nat.lt_of_not_ge hmn)
    let j0 : Fin n := ⟨0, hn⟩
    have hcol_indep : iIndepFun (fun i : Fin m => A i j0) μ := by
      exact hA.independent.precomp (g := fun i : Fin m => (i, j0)) (by
        intro i₁ i₂ h
        simpa using congrArg Prod.fst h)
    have hcol_tail :=
      randomVector_norm_lower_tail_of_subgaussian_mgf_bound (μ := μ) (n := m) hm
        (X := fun i : Fin m => A i j0) (K := K) hK hcol_indep
        (fun i => hentry i j0) (fun i => hA.second_moment_one i j0)
        (t / 2) (by linarith)
    have hsqrt_le : √(n : ℝ) ≤ √(m : ℝ) := by
      exact sqrt_le_sqrt (by exact_mod_cast hnm)
    have hthreshold :
        (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤ √(m : ℝ) - t / 2 := by
      linarith
    have hsubset :
        {ω | √(m : ℝ) - t / 2 ≤
          ‖HansonWright.randomVector (fun i : Fin m => A i j0) ω‖} ⊆
        {ω |
          (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤
            matrixOperatorNorm (randomMatrix A ω)} := by
      intro ω hω
      have hcol_le := norm_matrixColumnVector_le_matrixOperatorNorm (randomMatrix A ω) j0
      calc
        (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤ √(m : ℝ) - t / 2 := hthreshold
        _ ≤ ‖HansonWright.randomVector (fun i : Fin m => A i j0) ω‖ := hω
        _ = ‖matrixColumnVector (randomMatrix A ω) j0‖ := by
              rw [matrixColumnVector_randomMatrix_eq_randomVector]
        _ ≤ matrixOperatorNorm (randomMatrix A ω) := hcol_le
    have hmono :
        (μ {ω | √(m : ℝ) - t / 2 ≤
          ‖HansonWright.randomVector (fun i : Fin m => A i j0) ω‖}).toReal ≤
        (μ {ω |
          (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤
            matrixOperatorNorm (randomMatrix A ω)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset)
    calc
      (μ {ω |
          (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤
            matrixOperatorNorm (randomMatrix A ω)}).toReal
          ≥ (μ {ω | √(m : ℝ) - t / 2 ≤
              ‖HansonWright.randomVector (fun i : Fin m => A i j0) ω‖}).toReal := hmono
      _ ≥ 1 - 2 *
            exp (-(randomVectorLowerTailConstant * (t / 2) ^ 2 / K ^ 4)) := hcol_tail
      _ = 1 - 2 * exp (-((randomVectorLowerTailConstant / 4) * t ^ 2 / K ^ 4)) := by
            ring_nf
end RMT
