-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuous_trace_rpow_log_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:50:25.97217+00:00
-- url     : https://prove2.me/submissions/49b2fc57-bde5-4db4-9f9c-f8df2a6e4431

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Theorems.hex_b3.hex_f8.Thm_CFCTransport_cfc_rpow_toCLM
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_bc.hex_7c.Thm_TensorCFC_cfc_real_apply_eigenvector
import Theorems.hex_7c.hex_8d.Thm_TensorCFC_mem_spectrum_real_of_eigenvector
import Theorems.hex_4a.hex_17.Thm_TensorCFC_rpow_apply_eigenvector_linear
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
section EigenvectorTransport
open QuantumState
private lemma rpow_apply_eigenvector_clm_support {ℋ : Type*} [Qudit ℋ]
    (T : B ℋ) (hT : 0 ≤ T) (p : ℝ) (v : ℋ) (μ : ℝ)
    (hv : T v = (algebraMap ℝ ℂ μ) • v) (hμ : μ ∈ spectrum ℝ T) :
    CFC.rpow T p v = (algebraMap ℝ ℂ (μ ^ p)) • v := by
  letI : IsScalarTower ℝ ℂ (B ℋ) := RestrictScalars.isScalarTower ℝ ℂ (B ℋ)
  letI : IsScalarTower ℝ ℂ (L ℋ) := RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
  have hμL : μ ∈ spectrum ℝ (T : L ℋ) := by
    rw [← spectrum.preimage_algebraMap ℂ (R := ℝ)] at hμ ⊢
    simpa only [ContinuousLinearMap.spectrum_eq] using hμ
  have hp := congrArg (fun A : B ℋ => A v)
    (CFCTransport.cfc_rpow_toCLM (T : L ℋ) p)
  change CFC.rpow (T : L ℋ) p v = CFC.rpow T p v at hp
  rw [← hp]
  exact TensorCFC.rpow_apply_eigenvector_linear (T : L ℋ)
    ((ContinuousLinearMap.coe_le_coe_iff _ _).mpr hT) p v μ hv hμL
end EigenvectorTransport
section RepresentationSupport
open QuantumState SandwichedRenyiRelativeEntropy
open scoped ComplexOrder NNReal Topology
universe uDef
variable {ℋ : Type uDef} [Qudit ℋ]
end RepresentationSupport
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
end

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {K : B H} (hK : 0 ≤ K) :
    Continuous (fun s : ℝ => (Tr ((CFC.rpow K s * CFC.log K : B H) : L H)).re) := by
  classical
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive K).mp hK
  let b := hpos.isSymmetric.eigenvectorBasis rfl
  let eig := hpos.isSymmetric.eigenvalues rfl
  have heig (i) : K (b i) = (eig i : ℂ) • b i :=
    hpos.isSymmetric.apply_eigenvectorBasis rfl i
  have hnn (i) : 0 ≤ eig i := hpos.toLinearMap.nonneg_eigenvalues rfl i
  have hpow (s : ℝ) (i) : CFC.rpow K s (b i) = ((eig i ^ s : ℝ) : ℂ) • b i :=
    rpow_apply_eigenvector_clm_support K hK s (b i) (eig i) (heig i)
      (TensorCFC.mem_spectrum_real_of_eigenvector (b.orthonormal.ne_zero i) (heig i))
  have hlog (i) : CFC.log K (b i) = ((Real.log (eig i) : ℝ) : ℂ) • b i := by
    unfold CFC.log
    exact TensorCFC.cfc_real_apply_eigenvector (IsSelfAdjoint.of_nonneg hK) Real.log (heig i)
      (TensorCFC.mem_spectrum_real_of_eigenvector (b.orthonormal.ne_zero i) (heig i))
  have htrace (s : ℝ) : (Tr ((CFC.rpow K s * CFC.log K : B H) : L H)).re =
      ∑ i, eig i ^ s * Real.log (eig i) := by
    rw [LinearMap.trace_eq_sum_inner
      (T := (CFC.rpow K s * CFC.log K).toLinearMap) b, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (inner ℂ (b i) (CFC.rpow K s (CFC.log K (b i)))).re = _
    rw [hlog, map_smul, hpow, smul_smul, inner_smul_right, b.inner_eq_one, mul_one]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  simp_rw [htrace]
  apply continuous_finset_sum
  intro i _
  rcases eq_or_lt_of_le (hnn i) with hi | hi
  · simp only [← hi, Real.log_zero, mul_zero]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro s
    exact (Real.hasStrictDerivAt_const_rpow hi s).hasDerivAt.continuousAt.mul continuousAt_const
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
