-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.aeval_apply_eigenvector_lm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:52:26.908711+00:00
-- url     : https://prove2.me/submissions/6997e4c4-16af-46bf-9e98-83359bbc0e85

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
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
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
omit [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution (A : L H) (μ : ℂ) (v : H)
    (hv : A v = μ • v) (q : Polynomial ℝ) :
    Polynomial.aeval A q v = Polynomial.aeval μ q • v := by
  letI : IsScalarTower ℝ ℂ (L H) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  have hp (n : ℕ) : (A ^ n) v = μ ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      change (A ^ n) (A v) = _
      rw [hv, map_smul, ih, smul_smul, pow_succ']
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial]
    change (algebraMap ℝ (L H) r) ((A ^ n) v) = _
    rw [hp, map_smul, IsScalarTower.algebraMap_apply ℝ ℂ (L H)]
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, smul_smul, mul_comm]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
