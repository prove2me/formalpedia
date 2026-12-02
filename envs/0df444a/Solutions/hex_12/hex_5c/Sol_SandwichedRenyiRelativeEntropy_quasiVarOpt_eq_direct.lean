-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.quasiVarOpt_eq_direct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:26:53.016844+00:00
-- url     : https://prove2.me/submissions/bdeadd61-1702-4479-807d-42d79d17c4a5

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open LiebAndoTrace GeneralizedPerspectiveFunction
universe uDef
variable {ℋ : Type uDef} [Qudit ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution (α : ℝ) (ρ σ : L ℋ) :
    quasiVarOpt α ρ σ =
      CFC.rpow σ ((1 - α) / (2 * α)) *
        CFC.rpow (CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
          CFC.rpow σ ((1 - α) / (2 * α))) (α - 1) *
        CFC.rpow σ ((1 - α) / (2 * α)) := by
  rfl
end SandwichedRenyiRelativeEntropy
