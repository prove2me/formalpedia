-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.umegakiNorm_monotone_pd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:48:54.728061+00:00
-- url     : https://prove2.me/submissions/ba58d2db-627c-4d2d-9876-204e3899777f

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Theorems.hex_c2.hex_41.Thm_SandwichedRenyiRelativeEntropy_tendsto_sandwichedRenyiDiv_umegakiNorm_right
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_67.hex_a3.Thm_SandwichedRenyiRelativeEntropy_nonneg_of_pdSetLM
import Theorems.hex_d1.hex_19.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_monotone
import Theorems.hex_fe.hex_48.Thm_SandwichedRenyiRelativeEntropy_suppLE_of_pdSetLM_right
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
theorem _root_.solution
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ))
    (hΦρ : Φ.toFun ρ ∈ pdSetLM (ℋ := 𝒦))
    (hΦσ : Φ.toFun σ ∈ pdSetLM (ℋ := 𝒦)) :
    umegakiNorm (Φ.toFun ρ) (Φ.toFun σ) ≤ umegakiNorm ρ σ := by
  have hlim1 := tendsto_sandwichedRenyiDiv_umegakiNorm_right hΦρ hΦσ
  have hlim2 := tendsto_sandwichedRenyiDiv_umegakiNorm_right hρ hσ
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα1 : (1 : ℝ) < α := hα
  have hNN := sandwichedRenyiDivNN_monotone Φ (by linarith) (ne_of_gt hα1)
    (nonneg_of_pdSetLM hρ) (nonneg_of_pdSetLM hσ)
  have hsupp := suppLE_of_pdSetLM_right ρ hσ
  have hΦsupp := suppLE_of_pdSetLM_right (Φ.toFun ρ) hΦσ
  simp only [sandwichedRenyiDivNN] at hNN
  rw [if_neg, if_neg] at hNN
  · exact_mod_cast hNN
  · rintro (⟨_, hnot⟩ | ⟨hlt, _⟩)
    · exact hnot hsupp
    · linarith
  · rintro (⟨_, hnot⟩ | ⟨hlt, _⟩)
    · exact hnot hΦsupp
    · linarith
end SandwichedRenyiRelativeEntropy
