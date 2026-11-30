-- Prove2me | solution 1 for NRR.BarredPermutation.prime_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:09:25.417109+00:00
-- url     : https://prove2.me/submissions/bb21a7fc-14d7-4e6b-8b7d-8795d1e16088

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation
namespace NRR.BarredPermutation
theorem _root_.solution
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (c : BarredPermutation p) :
    g • c = c.relabel (PrimeSymmetry.toPerm hp g) :=
  rfl
end NRR.BarredPermutation
