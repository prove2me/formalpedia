-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.codedDeletionCoefficient_removal_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:54:37.148556+00:00
-- url     : https://prove2.me/submissions/0148e9f7-eb39-42e3-a77a-fd712e88f7dd

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Theorems.hex_b7.hex_e4.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_codedFaceTerm_removalPartner
import Theorems.hex_91.hex_c2.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_removalPartner_involutive
import Theorems.hex_12.hex_47.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_removalPartner_ne
import Theorems.hex_de.hex_69.Thm_SphereOddDegree_AffineBarycentricSubdivision_finite_sum_cancel_of_fixedPointFree_involution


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
    (hp : Nat.Prime p)
    (target : Simplex p (p - 2))
    (i : Fin (p - 2)) :
    codedDeletionCoefficient hp target i.succ.castSucc = 0 := by
  unfold codedDeletionCoefficient
  exact finite_sum_cancel_of_fixedPointFree_involution
    (removalPartner hp i)
    (removalPartner_involutive hp i)
    (removalPartner_ne hp i)
    (codedFaceTerm hp target i.succ.castSucc)
    (codedFaceTerm_removalPartner hp target i)
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
