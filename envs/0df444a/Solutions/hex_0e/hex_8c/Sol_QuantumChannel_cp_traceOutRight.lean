-- Prove2me | solution 1 for QuantumChannel.cp_traceOutRight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:50:35.974462+00:00
-- url     : https://prove2.me/submissions/6afb8e22-6a03-4387-817c-7ae5c7351cdf

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_9d.hex_e1.Thm_QuantumChannel_krausRep_traceOutRight
import Theorems.hex_79.hex_66.Thm_QuantumChannel_cp_of_krausRep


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
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (b : OrthonormalBasis κ ℂ F) :
    IsCompletelyPositive (traceOutRight (ℋ₂ := E) (ℋ₃ := F)) := by
  exact cp_of_krausRep
    (ℋ₁ := E ⊗[ℂ] F) (ℋ₂ := E)
    (traceOutRight (ℋ₂ := E) (ℋ₃ := F))
    (krausRep_traceOutRight b)
end QuantumChannel
