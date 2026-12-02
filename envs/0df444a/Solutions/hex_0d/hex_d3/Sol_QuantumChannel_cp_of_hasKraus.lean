-- Prove2me | solution 1 for QuantumChannel.cp_of_hasKraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:55.463172+00:00
-- url     : https://prove2.me/submissions/43206576-151a-48ae-b250-01f7aab33302

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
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
    (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    HasKraus Φ → IsCompletelyPositive Φ := by
  rintro ⟨κ, hκ, hκ', hΦ⟩
  letI : DecidableEq κ := hκ
  letI : Fintype κ := hκ'
  exact cp_of_krausRep Φ hΦ
end QuantumChannel
