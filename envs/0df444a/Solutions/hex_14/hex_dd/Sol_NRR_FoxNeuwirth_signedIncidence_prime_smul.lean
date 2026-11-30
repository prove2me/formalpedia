-- Prove2me | solution 1 for NRR.FoxNeuwirth.signedIncidence_prime_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:34:09.648315+00:00
-- url     : https://prove2.me/submissions/63519f0c-4438-4d43-8081-666c79662d2c

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
import Theorems.hex_fb.hex_c7.Thm_NRR_FoxNeuwirth_signedIncidence_relabel

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (a b : BarredPermutation p) :
    signedIncidence (g • a) (g • b) =
      a.orientationTransport (PrimeSymmetry.toPerm hp g) *
        b.orientationTransport (PrimeSymmetry.toPerm hp g) *
          signedIncidence a b := by
  exact signedIncidence_relabel (PrimeSymmetry.toPerm hp g) a b
end NRR.FoxNeuwirth
