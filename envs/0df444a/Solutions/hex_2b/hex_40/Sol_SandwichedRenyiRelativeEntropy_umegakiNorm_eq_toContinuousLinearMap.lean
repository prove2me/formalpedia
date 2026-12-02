-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.umegakiNorm_eq_toContinuousLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:43:49.79104+00:00
-- url     : https://prove2.me/submissions/774ac212-3b9b-40a2-a346-3aa380fb53b9

import Definitions.hex_d1.hex_bb.Def_Quantum_QuantumEntropy_Common_Support
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_42.hex_dd.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneCore
import Theorems.hex_54.hex_32.Thm_CFCTransport_cfc_log_toCLM


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ] (ρ σ : L ℋ) :
    umegakiNorm ρ σ =
      (Tr (((ρ.toContinuousLinearMap *
        (CFC.log ρ.toContinuousLinearMap - CFC.log σ.toContinuousLinearMap) : B ℋ) :
          L ℋ))).re / (Tr ρ).re := by
  rw [umegakiNorm, ← CFCTransport.cfc_log_toCLM ρ,
    ← CFCTransport.cfc_log_toCLM σ]
  rfl
end SandwichedRenyiRelativeEntropy
