-- Prove2me | solution 1 for QuantumChannel.hasRankKraus_of_amplificationPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:14.265735+00:00
-- url     : https://prove2.me/submissions/d3cc659b-d895-4229-9243-6bec0f1d9271

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_e7.hex_cb.Thm_QuantumChannel_choiPositive_of_amplificationPositive
import Theorems.hex_9a.hex_b4.Thm_QuantumChannel_hasRankKraus_of_choiPositive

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
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    AmplificationPositive Φ → HasRankKraus b Φ :=
  hasRankKraus_of_choiPositive b Φ ∘
    choiPositive_of_amplificationPositive b Φ
end QuantumChannel
