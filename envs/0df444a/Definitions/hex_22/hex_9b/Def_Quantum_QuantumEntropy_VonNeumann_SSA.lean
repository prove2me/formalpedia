-- Prove2me | Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
-- name    : Quantum_QuantumEntropy_VonNeumann_SSA
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T03:51:55.593547+00:00
-- url     : https://prove2.me/theorems/229bedfc-847d-565f-a1dc-3ccf5b91849c
-- title:
--   SSA
-- statement:
--   Definitions and structural lemmas for SSA, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
set_option autoImplicit true
namespace VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
section LinearMapCarrier
variable {ℋ₁ ℋ₂ ℋ₃ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃]
end LinearMapCarrier
section CLMCarrier
variable {ℋ₁ ℋ₂ ℋ₃ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃]
end CLMCarrier
section PdSetBridge
variable {ℋ : Type u} [Qudit ℋ]
end PdSetBridge
section FaithfulClosure
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
end FaithfulClosure
section MarginalFaithfulMix
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ℋ₃ : Type u} [Qudit ℋ₃]
end MarginalFaithfulMix
section SSA
variable {ℋA ℋB ℋC : Type u} [Qudit ℋA] [Qudit ℋB] [Qudit ℋC]
variable [Nontrivial ℋA] [Nontrivial ℋB] [Nontrivial ℋC]
end SSA
end VonNeumann


