-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuous_weightedScalar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:51:03.908191+00:00
-- url     : https://prove2.me/submissions/9a233f48-b8ef-45ac-98fc-082b8e122132

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Theorems.hex_a4.hex_e6.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_continuousAt_weightedScalar

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {s : ℝ} (hs : 0 < s) :
    Continuous (weightedScalar s) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuousAt_weightedScalar (p := (s, x)) hs).comp
    (continuousAt_const.prodMk continuousAt_id)
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
