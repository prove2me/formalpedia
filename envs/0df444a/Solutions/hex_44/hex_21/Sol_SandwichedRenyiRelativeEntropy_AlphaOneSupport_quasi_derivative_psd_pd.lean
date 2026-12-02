-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.quasi_derivative_psd_pd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:53:30.525811+00:00
-- url     : https://prove2.me/submissions/ae2f665c-6612-4790-b4f2-e61d645084ae

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
import Theorems.hex_6e.hex_48.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_weighted_log_joint_continuity
import Theorems.hex_d8.hex_f1.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_quasi_derivative_psd_pd_of_joint_continuity


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ)
    (hσ : σ ∈ pdSetLM) :
    HasDerivAt (fun α => (sandwichedQuasi α ρ σ).re)
      (Tr (ρ * (CFC.log ρ - CFC.log σ))).re 1 := by
  exact quasi_derivative_psd_pd_of_joint_continuity hρ hσ
    (weighted_log_joint_continuity (ρ := ρ.toContinuousLinearMap)
      (σ := σ.toContinuousLinearMap) hρ hσ)
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
