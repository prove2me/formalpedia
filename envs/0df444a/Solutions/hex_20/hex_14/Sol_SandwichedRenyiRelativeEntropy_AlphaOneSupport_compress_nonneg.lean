-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:48:17.189144+00:00
-- url     : https://prove2.me/submissions/f372153d-d0af-4247-9596-fa270c25a65d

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
omit [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) : 0 ≤ compress σ ρ := by
  rw [LinearMap.nonneg_iff_isPositive]
  have hp := (LinearMap.nonneg_iff_isPositive ρ).mp hρ
  constructor
  · intro x y
    change inner ℂ ((supportSpace σ).orthogonalProjection (ρ x)) y =
      inner ℂ x ((supportSpace σ).orthogonalProjection (ρ y))
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,
      Submodule.inner_orthogonalProjection_eq_of_mem_left]
    exact hp.isSymmetric x y
  · intro x
    change 0 ≤ RCLike.re (inner ℂ ((supportSpace σ).orthogonalProjection (ρ x)) x)
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_right]
    exact hp.2 x
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
