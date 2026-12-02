-- Prove2me | Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
-- name    : Quantum_QuantumMechanics_OperatorBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:34:40.818249+00:00
-- url     : https://prove2.me/theorems/32965e7e-8ac6-5b1d-be62-f94d4b7e5aeb
-- title:
--   Operator Bridge
-- statement:
--   Definitions and structural lemmas for Operator Bridge, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
set_option autoImplicit true
namespace QuantumChannel
open QuantumState
universe u
noncomputable def linearToContinuousEndStarAlgEquiv
    (ℋ : Type*) [Qudit ℋ] :
    L ℋ ≃⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ) where
  toFun := LinearMap.toContinuousLinearMap
  invFun := ContinuousLinearMap.toLinearMap
  left_inv := by intro A; rfl
  right_inv := by intro A; ext x; rfl
  map_mul' := by intro A B; rfl
  map_add' := by intro A B; rfl
  map_smul' := by intro c A; rfl
  map_star' := by
    intro A
    rw [LinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    exact LinearMap.adjoint_toContinuousLinearMap A
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end QuantumChannel


