-- Prove2me | solution 1 for UmegakiDPI.tendsto_umegakiNorm_perturb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:26.379152+00:00
-- url     : https://prove2.me/submissions/a9d9d1af-51f6-43d8-b4c7-318bdd60dd71

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
import Theorems.hex_b3.hex_e0.Thm_UmegakiDPI_tendsto_tr_perturb_mul_log_perturb
import Theorems.hex_51.hex_c9.Thm_UmegakiDPI_tendsto_tr_perturb
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_b3.hex_c1.Thm_QuantumEntropy_trace_re_pos_of_ne_zero
import Theorems.hex_2b.hex_40.Thm_SandwichedRenyiRelativeEntropy_umegakiNorm_eq_toContinuousLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
namespace UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
section Umegaki
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ] in
private lemma reduction_trace_sub (A B : ℋ →L[ℂ] ℋ) :
    Tr ((A - B : ℋ →L[ℂ] ℋ) : L ℋ) =
      Tr (A : L ℋ) -
        Tr (B : L ℋ) := by
  change traceCLM (A - B) = traceCLM A - traceCLM B
  exact map_sub traceCLM A B
omit [Nontrivial ℋ] in
private lemma reduction_toCLM_toLinearMap (f : B ℋ) :
    (f : L ℋ).toContinuousLinearMap = f := by
  ext x
  rfl
private lemma tendsto_umegakiNorm_perturb_clm {ρ σ : B ℋ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hρ0 : ρ ≠ 0)
    (hsupp : SupportLE (ρ : L ℋ) (σ : L ℋ)) :
    Filter.Tendsto (fun ε : ℝ => umegakiNorm
      ((ρ + (ε : ℂ) • 1 : B ℋ) : L ℋ) ((σ + (ε : ℂ) • 1 : B ℋ) : L ℋ))
      (𝓝[>] (0:ℝ)) (𝓝 (umegakiNorm (ρ : L ℋ) (σ : L ℋ))) := by
  have hcrossρ := tendsto_tr_perturb_mul_log_perturb (ρ := ρ) (σ := ρ) hρ (le_refl _)
  have hcrossσ := tendsto_tr_perturb_mul_log_perturb (ρ := ρ) (σ := σ) hσ hsupp
  have hnum : Filter.Tendsto
      (fun ε : ℝ => (Tr (ContinuousLinearMap.toLinearMap
        ((ρ + (ε : ℂ) • 1) *
          (CFC.log (ρ + (ε : ℂ) • 1) - CFC.log (σ + (ε : ℂ) • 1))))).re)
      (𝓝[>] (0:ℝ)) (𝓝 ((Tr (ContinuousLinearMap.toLinearMap
        (ρ * (CFC.log ρ - CFC.log σ)))).re)) := by
    have heqf : (fun ε : ℝ => (Tr (ContinuousLinearMap.toLinearMap
        ((ρ + (ε : ℂ) • 1) *
          (CFC.log (ρ + (ε : ℂ) • 1) - CFC.log (σ + (ε : ℂ) • 1))))).re) =
        (fun ε : ℝ =>
          (Tr (ContinuousLinearMap.toLinearMap
            ((ρ + (ε : ℂ) • 1) * CFC.log (ρ + (ε : ℂ) • 1)))).re -
          (Tr (ContinuousLinearMap.toLinearMap
            ((ρ + (ε : ℂ) • 1) * CFC.log (σ + (ε : ℂ) • 1)))).re) := by
      funext ε
      simp only [mul_sub, reduction_trace_sub, Complex.sub_re]
    rw [heqf, show (Tr (ContinuousLinearMap.toLinearMap
          (ρ * (CFC.log ρ - CFC.log σ)))).re =
          (Tr (ContinuousLinearMap.toLinearMap (ρ * CFC.log ρ))).re -
            (Tr (ContinuousLinearMap.toLinearMap (ρ * CFC.log σ))).re from by
        simp only [mul_sub, reduction_trace_sub, Complex.sub_re]]
    exact hcrossρ.sub hcrossσ
  have hden0 : (Tr (ContinuousLinearMap.toLinearMap ρ)).re ≠ 0 :=
    ne_of_gt (QuantumEntropy.trace_re_pos_of_ne_zero
      ((ContinuousLinearMap.coe_le_coe_iff _ _).mpr hρ)
      (fun h => hρ0 (by ext x; exact congrArg (fun A : L _ => A x) h)))
  have hres := hnum.div (tendsto_tr_perturb (ρ := ρ)) hden0
  simpa only [umegakiNorm_eq_toContinuousLinearMap, reduction_toCLM_toLinearMap, Pi.div_def] using hres
end Umegaki
end UmegakiDPI
end

set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace UmegakiDPI
theorem _root_.solution {ρ σ : L ℋ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hρ0 : ρ ≠ 0)
    (hsupp : SupportLE ρ σ) :
    Filter.Tendsto (fun ε : ℝ => umegakiNorm (ρ + (ε : ℂ) • 1) (σ + (ε : ℂ) • 1))
      (𝓝[>] (0:ℝ)) (𝓝 (umegakiNorm ρ σ)) := by
  let ρc : B ℋ := ρ.toContinuousLinearMap
  let σc : B ℋ := σ.toContinuousLinearMap
  have hρc : 0 ≤ ρc := (ContinuousLinearMap.coe_le_coe_iff 0 ρc).mp hρ
  have hσc : 0 ≤ σc := (ContinuousLinearMap.coe_le_coe_iff 0 σc).mp hσ
  have hρc0 : ρc ≠ 0 := by
    intro h
    apply hρ0
    exact LinearMap.toContinuousLinearMap.injective h
  have hlim := tendsto_umegakiNorm_perturb_clm hρc hσc hρc0 hsupp
  simpa [ρc, σc] using hlim
end UmegakiDPI
