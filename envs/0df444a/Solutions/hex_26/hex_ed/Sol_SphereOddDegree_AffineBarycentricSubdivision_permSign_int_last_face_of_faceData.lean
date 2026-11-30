-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.permSign_int_last_face_of_faceData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:38:52.084754+00:00
-- url     : https://prove2.me/submissions/bfd64c3d-bc07-4ad5-992a-28f3c3499d87

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Theorems.hex_9f.hex_5f.Thm_SphereOddDegree_AffineBarycentricSubdivision_permSign_units_last_face_of_faceData

set_option autoImplicit true
open scoped BigOperators
open Equiv Equiv.Perm
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hj : j = π (lastVertex n))
    (hρ : ∀ t : Fin (n + 1), j.succAbove (ρ t) = π (Fin.castSucc t)) :
    (((-1 : ℤˣ) ^ (n + 1)) * Equiv.Perm.sign π : ℤˣ) =
      (((-1 : ℤˣ) ^ j.val) * Equiv.Perm.sign ρ : ℤˣ) := by
  exact permSign_units_last_face_of_faceData π j ρ hj hρ
end SphereOddDegree.AffineBarycentricSubdivision
