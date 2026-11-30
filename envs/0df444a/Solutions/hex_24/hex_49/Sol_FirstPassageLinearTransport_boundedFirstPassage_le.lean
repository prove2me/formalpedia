-- Prove2me | solution 1 for FirstPassageLinearTransport.boundedFirstPassage_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:08:16.612923+00:00
-- url     : https://prove2.me/submissions/05c4f56a-cb11-46f5-8364-335c422204e4

import Definitions.hex_f9.hex_30.Def_FirstPassageLinearTransport_BarrierDensity
import Definitions.hex_24.hex_fc.Def_FirstPassageLinearTransport_Transport
import Definitions.hex_37.hex_d3.Def_FirstPassageLinearTransport_Pullback
import Theorems.hex_20.hex_8c.Thm_FirstPassageLinearTransport_boundedFirstPassage_eq_find

set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution {Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbit k n ≤ Y) :
    boundedFirstPassage Y H n ≤ H := by
  rw [boundedFirstPassage_eq_find h]
  exact (Nat.find_spec h).1
end FirstPassageLinearTransport
