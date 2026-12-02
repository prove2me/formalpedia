-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_log_compress_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:55:23.165942+00:00
-- url     : https://prove2.me/submissions/7f64ace6-4b89-41ce-bcdb-ac27017fad03

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_4a.hex_04.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_cfc_compress_apply_lm

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) (x : supportSpace σ) :
    (CFC.log (compress σ A) x : H) = CFC.log A (x : H) := by
  exact coe_cfc_compress_apply_lm hA hsupp Real.log x
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
