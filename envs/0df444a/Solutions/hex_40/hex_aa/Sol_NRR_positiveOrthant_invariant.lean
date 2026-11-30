-- Prove2me | solution 1 for NRR.positiveOrthant_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:41:18.246907+00:00
-- url     : https://prove2.me/submissions/b95ab03f-c204-4263-85fd-53c851eb5ee1

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants

set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}
namespace NRR
theorem _root_.solution (hp : Nat.Prime p) :
    IsPrimeInvariant (hp := hp) (positiveOrthant p) := by
  intro g v hv i
  exact hv _
end NRR
