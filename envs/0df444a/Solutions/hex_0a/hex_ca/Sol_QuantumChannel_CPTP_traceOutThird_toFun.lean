-- Prove2me | solution 1 for QuantumChannel.CPTP.traceOutThird_toFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:19.642186+00:00
-- url     : https://prove2.me/submissions/008d7700-544f-423b-b021-8a6a8be78800

import Definitions.hex_98.hex_ad.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceCPTP
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP

set_option autoImplicit true
open QuantumChannel
open QuantumState TensorProduct
universe u
variable {ℋ₁ ℋ₂ ℋ₃ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃]
namespace QuantumChannel
namespace CPTP
theorem _root_.solution
    (ρ : L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) :
    (CPTP.traceOutThird ℋ₁ ℋ₂ ℋ₃).toFun ρ =
      QuantumChannel.traceOutThird ρ :=
  rfl
end CPTP
end QuantumChannel
