-- Prove2me | solution 1 for QuantumChannel.CPTP.traceOutLeft_toFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:55:19.046902+00:00
-- url     : https://prove2.me/submissions/5e214c6b-f7c8-4999-a9d8-fe32346f9f08

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_98.hex_ad.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceCPTP

set_option autoImplicit true
open QuantumChannel
open QuantumState TensorProduct
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
namespace QuantumChannel
namespace CPTP
theorem _root_.solution (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂)) :
    (CPTP.traceOutLeft ℋ₁ ℋ₂).toFun ρ =
      QuantumChannel.traceOutLeft ρ :=
  rfl
end CPTP
end QuantumChannel
