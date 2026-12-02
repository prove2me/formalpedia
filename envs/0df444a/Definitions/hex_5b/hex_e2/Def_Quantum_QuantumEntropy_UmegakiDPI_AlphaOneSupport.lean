-- Prove2me | Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
-- name    : Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:47:42.749448+00:00
-- url     : https://prove2.me/theorems/5be2824d-58d1-5770-b51b-800d81792f2e
-- title:
--   Alpha One Support
-- statement:
--   Definitions and structural lemmas for Alpha One Support, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
set_option autoImplicit true
section EigenvectorTransport
open QuantumState
end EigenvectorTransport
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
namespace AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
@[reducible] noncomputable def subspaceQudit (S : Submodule ℂ H) : Qudit S :=
  { toNormedAddCommGroup := S.normedAddCommGroup
    toInnerProductSpace := S.innerProductSpace
    toCompleteSpace := @IsClosed.completeSpace_coe H _ _ (S : Set H)
      S.closed_of_finiteDimensional
    fg_top := Module.Finite.fg_top }
attribute [local instance] subspaceQudit
noncomputable abbrev supportSpace (σ : L H) := (LinearMap.ker σ)ᗮ
noncomputable def compress (σ A : L H) : L (supportSpace σ) :=
  (supportSpace σ).orthogonalProjection.toLinearMap ∘ₗ A ∘ₗ (supportSpace σ).subtype
noncomputable def lift (σ : L H) (A : L (supportSpace σ)) : L H :=
  (supportSpace σ).subtype ∘ₗ A ∘ₗ (supportSpace σ).orthogonalProjection.toLinearMap
end AlphaOneSupport
end SandwichedRenyiRelativeEntropy


