-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:38:35.572758+00:00
-- url     : https://prove2.me/submissions/8e1a0846-84d7-4b6d-9d22-0653f27eae10

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_55.hex_dd.Thm_SphereOddDegree_degreeOfIso_const

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) (c : Sphere n) :
    o.degree (ContinuousMap.const (Sphere n) c) = 0 :=
  degreeOfIso_const (o.iso n) hn c
end SphereOddDegree.SphereOrientation
