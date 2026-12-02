-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.tendsto_of_log_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:48:51.295153+00:00
-- url     : https://prove2.me/submissions/ac3e0b8a-1127-4111-ad2f-488fccfdfe92

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_b3.hex_c1.Thm_QuantumEntropy_trace_re_pos_of_ne_zero
import Theorems.hex_a8.hex_f5.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_one_re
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
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ)
    (hd : HasDerivAt (fun α => Real.log (sandwichedQuasi α ρ σ).re)
      (umegakiNorm ρ σ) 1) :
    Filter.Tendsto (fun α => sandwichedRenyiDiv α ρ σ) (𝓝[≠] (1 : ℝ))
      (𝓝 (umegakiNorm ρ σ)) := by
  have hTr := QuantumEntropy.trace_re_pos_of_ne_zero hρ hρ0
  have hQ1 : (sandwichedQuasi 1 ρ σ).re = (Tr ρ).re :=
    sandwichedQuasi_one_re ρ.toContinuousLinearMap σ.toContinuousLinearMap hσ hρ
  have he : ∀ᶠ α : ℝ in 𝓝 (1 : ℝ),
      (sandwichedQuasi α ρ σ).re ≠ 0 ∨ Real.log (Tr ρ).re = 0 := by
    by_cases hlog : Real.log (Tr ρ).re = 0
    · exact Filter.Eventually.of_forall fun _ => Or.inr hlog
    · have hn : Real.log (sandwichedQuasi 1 ρ σ).re ≠ 0 := by rwa [hQ1]
      filter_upwards [hd.continuousAt.eventually (eventually_ne_nhds hn)] with α hα
      exact Or.inl fun hz => hα (by rw [hz, Real.log_zero])
  refine hd.tendsto_slope.congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with α hα
  have hlogdiv : Real.log ((sandwichedQuasi α ρ σ).re / (Tr ρ).re) =
      Real.log (sandwichedQuasi α ρ σ).re - Real.log (Tr ρ).re := by
    by_cases hQ : (sandwichedQuasi α ρ σ).re = 0
    · simp [hQ, hα.resolve_left (not_not.mpr hQ)]
    · exact Real.log_div hQ (ne_of_gt hTr)
  rw [slope_def_field, hQ1, sandwichedRenyiDiv, hlogdiv]
  ring
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
