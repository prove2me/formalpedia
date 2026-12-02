-- Prove2me | solution 1 for VonNeumann.tendsto_vonNeumannEntropy_faithful_mix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:52:36.414054+00:00
-- url     : https://prove2.me/submissions/f31ae684-c8da-4803-9b60-6899b1631dfe

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Theorems.hex_9b.hex_36.Thm_UmegakiDPI_tendsto_tr_faithful_cross
import Theorems.hex_46.hex_a9.Thm_VonNeumann_vonNeumannEntropy_def


set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace VonNeumann
theorem _root_.solution {ρ : L ℋ}
    (hρ : 0 ≤ ρ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun lam : ℝ => vonNeumannEntropy
        (((1 - lam : ℝ) : ℂ) • ρ + ((lam * c : ℝ) : ℂ) • 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (vonNeumannEntropy ρ)) := by
  simp_rw [vonNeumannEntropy_def]
  have hρ_clm : (0 : B ℋ) ≤ ρ.toContinuousLinearMap :=
    (ContinuousLinearMap.coe_le_coe_iff 0 ρ.toContinuousLinearMap).mpr hρ
  exact (UmegakiDPI.tendsto_tr_faithful_cross (A := ρ.toContinuousLinearMap)
    (B := ρ.toContinuousLinearMap) hρ_clm hρ_clm (le_refl _) hc).neg
end VonNeumann
