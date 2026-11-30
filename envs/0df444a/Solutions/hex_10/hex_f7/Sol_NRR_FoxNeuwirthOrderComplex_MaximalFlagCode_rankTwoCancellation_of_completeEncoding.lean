-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.rankTwoCancellation_of_completeEncoding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:58:06.037471+00:00
-- url     : https://prove2.me/submissions/3eb8d168-64fc-41b1-b489-f1c72eb9a176

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Theorems.hex_d1.hex_ec.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_codedDeletionCoefficient_internal_eq_zero
import Theorems.hex_1d.hex_22.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_deletionCoefficient_eq_codedDeletionCoefficient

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
    TopFlagSubdivision.RankTwoCancellationTheorem := by
  intro p hp target k hk
  rw [deletionCoefficient_eq_codedDeletionCoefficient hp (henc hp) target k]
  exact codedDeletionCoefficient_internal_eq_zero hp target k hk
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
