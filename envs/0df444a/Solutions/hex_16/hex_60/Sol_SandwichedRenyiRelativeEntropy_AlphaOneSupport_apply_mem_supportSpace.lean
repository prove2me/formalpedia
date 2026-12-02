-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.apply_mem_supportSpace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:48:05.294696+00:00
-- url     : https://prove2.me/submissions/d93ac2fa-a7ea-4d39-8cf3-fceb95eb8ff0

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) (hsupp : SupportLE ρ σ)
    (x : H) : ρ x ∈ supportSpace σ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hsym := ((LinearMap.nonneg_iff_isPositive ρ).mp hρ).isSymmetric
  rw [← hsym, show ρ y = 0 from hsupp hy, inner_zero_left]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
