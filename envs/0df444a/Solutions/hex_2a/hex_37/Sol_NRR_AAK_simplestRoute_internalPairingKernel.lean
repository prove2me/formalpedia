-- Prove2me | solution 1 for NRR.AAK.simplestRoute_internalPairingKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:40.778876+00:00
-- url     : https://prove2.me/submissions/4f20d858-99c3-4087-ab59-973c61f93548

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Theorems.hex_8e.hex_9d.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_bottomPartner_involutive

set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.AAK
namespace NRR.AAK
theorem _root_.solution :
    ∀ {p : Nat} (hp : Nat.Prime p),
      Function.Involutive
        (FoxNeuwirthOrderComplex.MaximalFlagCode.bottomPartner hp) :=
  fun hp => FoxNeuwirthOrderComplex.MaximalFlagCode.bottomPartner_involutive hp
end NRR.AAK
