-- Prove2me | solution 1 for QuantumChannel.continuous_outerL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:55:59.787186+00:00
-- url     : https://prove2.me/submissions/9b362a0e-5867-4498-a838-ce442cb52f41

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic

set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
namespace QuantumChannel
theorem _root_.solution {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ] (u : ℋ) :
    Continuous (fun v : ℋ => (outer_product u v).toContinuousLinearMap) :=
  (outerL u).continuous_of_finiteDimensional
end QuantumChannel
