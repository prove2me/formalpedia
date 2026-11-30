-- Prove2me | solution 1 for NRR.OrbitRepresentativeData.orbitSum_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:45:17.262736+00:00
-- url     : https://prove2.me/submissions/810f03e4-ec42-4d87-8c3b-0ed3b777fddc

import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
import Definitions.hex_56.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitRepresentatives

set_option autoImplicit true
open NRR
open scoped BigOperators
open NRR.OrbitRepresentativeData
variable {G X R : Type*}
  [Group G] [MulAction G X] [Fintype G] [Fintype X]
  [DecidableEq X] [CommRing R]
namespace NRR.OrbitRepresentativeData
theorem _root_.solution
    (D : OrbitRepresentativeData G X) {f g : X → R}
    (h : ∀ x ∈ D.representatives, f x = g x) :
    D.orbitSum f = D.orbitSum g := by
  classical
  exact Finset.sum_congr rfl h
end NRR.OrbitRepresentativeData
