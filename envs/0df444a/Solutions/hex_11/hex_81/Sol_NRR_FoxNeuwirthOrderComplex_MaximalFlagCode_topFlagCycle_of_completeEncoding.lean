-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.topFlagCycle_of_completeEncoding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:59:14.002161+00:00
-- url     : https://prove2.me/submissions/b19ca41f-9ce7-4e70-af72-23fbb9b2202c

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Theorems.hex_10.hex_f7.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_rankTwoCancellation_of_completeEncoding
import Theorems.hex_bb.hex_86.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_cycle_of_rankTwo


set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution
    (henc : ∀ {p : Nat} (hp : Nat.Prime p), CompleteEncoding hp) :
    ∀ {p : Nat} (hp : Nat.Prime p), TopFlagSubdivision.boundary hp = 0 :=
  TopFlagSubdivision.cycle_of_rankTwo
    (rankTwoCancellation_of_completeEncoding henc)
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
