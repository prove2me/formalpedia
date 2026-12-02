-- Prove2me | solution 1 for QuantumChannel.hasRankKraus_of_cp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:17.543222+00:00
-- url     : https://prove2.me/submissions/eed060ab-f1d2-4ae6-b7a7-5e967445c57d

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_9a.hex_b4.Thm_QuantumChannel_hasRankKraus_of_choiPositive
import Theorems.hex_ca.hex_ad.Thm_QuantumChannel_choiPositive_of_cp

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
    (b : Module.Basis ι ℂ ℋ₁) (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    IsCompletelyPositive Φ → HasRankKraus b Φ :=
  hasRankKraus_of_choiPositive b Φ ∘
    choiPositive_of_cp b Φ
end QuantumChannel
