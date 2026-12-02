-- Prove2me | solution 1 for QuantumChannel.stinespringRep_of_krausRep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:52:29.179809+00:00
-- url     : https://prove2.me/submissions/fd7b65b9-f1df-4cd0-97a4-0838a0c31973

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_14.hex_af.Thm_QuantumChannel_traceOutRight_kraus
import Theorems.hex_9a.hex_0a.Thm_QuantumChannel_traceOutRightKraus_mono
attribute [local gcongr] QuantumChannel.traceOutRightKraus_mono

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
    (Φ : T ℋ₁ ℋ₂) :
    KrausRep Φ κ → StinespringRep Φ (EuclideanSpace ℂ κ) := by
  rintro ⟨A, hA⟩
  refine ⟨krausToStinespringOperator (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) A, ?_⟩
  intro X
  rw [hA X]
  simpa using (traceOutRight_kraus (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) A X).symm
end QuantumChannel
