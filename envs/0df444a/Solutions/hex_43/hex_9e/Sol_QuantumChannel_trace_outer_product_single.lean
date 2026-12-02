-- Prove2me | solution 1 for QuantumChannel.trace_outer_product_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:52.067849+00:00
-- url     : https://prove2.me/submissions/a4c9bb4e-a9ee-40e1-80fa-28dfa6e7bfff

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_89.hex_9b.Thm_QuantumChannel_trace_outer_product_basisFun

set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (a b : κ) :
    Tr (outer_product (EuclideanSpace.single a (1 : ℂ)) (EuclideanSpace.single b (1 : ℂ))) =
      if a = b then 1 else 0 := by
  simpa [EuclideanSpace.basisFun_apply] using
    (trace_outer_product_basisFun (κ := κ) a b)
end QuantumChannel
