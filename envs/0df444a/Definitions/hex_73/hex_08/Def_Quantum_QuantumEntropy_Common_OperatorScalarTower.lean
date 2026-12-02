-- Prove2me | Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
-- name    : Quantum_QuantumEntropy_Common_OperatorScalarTower
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:41:50.044271+00:00
-- url     : https://prove2.me/theorems/7308aae6-d526-5230-948f-4cfc8f26af1b
-- title:
--   Operator Scalar Tower
-- statement:
--   Definitions and structural lemmas for Operator Scalar Tower, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/OperatorScalarTower.lean

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
instance instIsScalarTowerRealComplexL {ℋ : Type u} [Qudit ℋ] :
    IsScalarTower ℝ ℂ (B ℋ) where
  smul_assoc r c x := by
    change (algebraMap ℝ ℂ r * c) • x = (algebraMap ℝ ℂ r) • (c • x)
    rw [mul_smul]
end SandwichedRenyiRelativeEntropy


