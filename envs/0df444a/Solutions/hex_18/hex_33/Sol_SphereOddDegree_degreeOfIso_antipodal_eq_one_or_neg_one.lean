-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_antipodal_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:08:35.06835+00:00
-- url     : https://prove2.me/submissions/3e810db6-3caa-4bbb-8d34-d6170b3d8eb2

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_52.hex_3b.Thm_SphereOddDegree_degreeOfIso_antipodal_sq

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n) :
    degreeOfIso e (antipodal n) = 1 ∨ degreeOfIso e (antipodal n) = -1 :=
  Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (degreeOfIso_antipodal_sq e))
end SphereOddDegree
