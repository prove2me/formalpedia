-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_antipodal_intCast_zmodTwo_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:28:29.844701+00:00
-- url     : https://prove2.me/submissions/152d85dc-979d-4d29-836a-e7f881993fbf

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_84.hex_70.Thm_SphereOddDegree_degreeOfIso_antipodal_intCast_zmodTwo_eq_one

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution {n : ℕ} :
    ((o.degree (antipodal n) : ZMod 2)) = 1 :=
  degreeOfIso_antipodal_intCast_zmodTwo_eq_one (o.iso n)
end SphereOddDegree.SphereOrientation
