-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.odd_degree_homeomorph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:28:16.98274+00:00
-- url     : https://prove2.me/submissions/6de7d47e-5d8b-4f88-90cb-3c2908bb9414

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_ed.hex_18.Thm_SphereOddDegree_odd_degreeOfIso_homeomorph

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution {n : ℕ} (h : Sphere n ≃ₜ Sphere n) :
    Odd (o.degree (h : C(Sphere n, Sphere n))) :=
  odd_degreeOfIso_homeomorph (o.iso n) h
end SphereOddDegree.SphereOrientation
