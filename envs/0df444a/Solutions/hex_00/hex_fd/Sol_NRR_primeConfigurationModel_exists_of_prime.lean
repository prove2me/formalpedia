-- Prove2me | solution 1 for NRR.primeConfigurationModel_exists_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:45:14.233267+00:00
-- url     : https://prove2.me/submissions/dabece80-bed0-42a8-b9b8-235427468483

import Definitions.hex_50.hex_6e.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellAtlas
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
import Definitions.hex_84.hex_28.Def_NRR_PrimePolyhedron_FoxNeuwirth_Phase5Complete

set_option autoImplicit true
open NRR
variable {p : ℕ}
attribute [instance]
  FoxNeuwirthPhase5Data.topCellFintype
  FoxNeuwirthPhase5Data.topCellDecidableEq
namespace NRR
theorem _root_.solution
    (hp : Nat.Prime p) :
    ∃ M : PrimeConfigurationModel hp,
      M = foxNeuwirthTopCellModel hp :=
  ⟨foxNeuwirthTopCellModel hp, rfl⟩
end NRR
