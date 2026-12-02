-- Prove2me | Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:28:59.536068+00:00
-- url     : https://prove2.me/theorems/e7c3eb9b-0463-56b9-bac0-0b96d3b8f4be
-- title:
--   Joint Convexity Linear
-- statement:
--   Definitions and structural lemmas for Joint Convexity Linear, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
section JointConvexity
open LiebAndoTrace GeneralizedPerspectiveFunction
open scoped MatrixOrder
universe u₃
variable {ℋ : Type u₃} [Qudit ℋ]
variable [Nontrivial ℋ]
noncomputable def conjugatePowerVar (p : ℝ) (B A X : L ℋ) : ℝ :=
  liebTraceMap p (star B) A X - (1 - p) * (Tr X).re
noncomputable abbrev traceLinear (A : L ℋ) : ℝ := (Tr A).re
end JointConvexity
section UnitaryInvariance
universe u₄
variable {ℋ : Type u₄} [Qudit ℋ]
open scoped NNReal
instance instIsScalarTowerNNRealComplexL : IsScalarTower ℝ≥0 ℂ (B ℋ) where
  smul_assoc r c x := by
    change (algebraMap ℝ≥0 ℂ r * c) • x = (algebraMap ℝ≥0 ℂ r) • (c • x)
    rw [mul_smul]
end UnitaryInvariance
section TensorMultiplicativity
open QuantumChannel TensorProduct
universe u₁ u₂
variable {ℋ₁ : Type u₁} {ℋ₂ : Type u₂} [Qudit ℋ₁] [Qudit ℋ₂]
end TensorMultiplicativity
end SandwichedRenyiRelativeEntropy


