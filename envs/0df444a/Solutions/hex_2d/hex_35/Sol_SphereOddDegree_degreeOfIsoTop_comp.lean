-- Prove2me | solution 1 for SphereOddDegree.degreeOfIsoTop_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:34:57.829504+00:00
-- url     : https://prove2.me/submissions/00ab2cf6-4e6c-48cb-9824-69dac9916993

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n)
    (g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    degreeOfIsoTop e (g ≫ h) = degreeOfIsoTop e h * degreeOfIsoTop e g := by
  unfold degreeOfIsoTop
  rw [(singularHomologyℤ n).map_comp, ← map_mul]
  rfl
end SphereOddDegree
