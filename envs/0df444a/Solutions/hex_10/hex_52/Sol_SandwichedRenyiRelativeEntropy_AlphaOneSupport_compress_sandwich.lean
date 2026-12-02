-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:56:11.50494+00:00
-- url     : https://prove2.me/submissions/b95b86d3-2bf4-4cc5-874c-a3a0bff6d5bd

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_79.hex_99.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_rpow_compress_apply
import Theorems.hex_88.hex_0a.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_compress_apply


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} [Nontrivial (supportSpace σ)]
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) (t : ℝ) :
    compress σ (CFC.rpow σ t * ρ * CFC.rpow σ t) =
      CFC.rpow (compress σ σ) t * compress σ ρ * CFC.rpow (compress σ σ) t := by
  ext x
  have he :
      (CFC.rpow (compress σ σ) t (compress σ ρ (CFC.rpow (compress σ σ) t x)) : H) =
      CFC.rpow σ t (ρ (CFC.rpow σ t (x : H))) := by
    rw [coe_rpow_compress_apply hσ (le_refl _), coe_compress_apply hρ hsupp,
      coe_rpow_compress_apply hσ (le_refl _)]
  change (supportSpace σ).starProjection
    (CFC.rpow σ t (ρ (CFC.rpow σ t (x : H)))) =
    (CFC.rpow (compress σ σ) t (compress σ ρ (CFC.rpow (compress σ σ) t x)) : H)
  rw [← he]
  exact (supportSpace σ).starProjection_eq_self_iff.mpr (Subtype.property _)
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
