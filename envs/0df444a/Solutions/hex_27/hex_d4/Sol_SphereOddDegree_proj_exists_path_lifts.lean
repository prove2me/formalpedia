-- Prove2me | solution 1 for SphereOddDegree.proj_exists_path_lifts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:51:33.936618+00:00
-- url     : https://prove2.me/submissions/81898a66-7cae-456e-9c3d-d561b819697f

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap


set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (γ : C(unitInterval, RP n)) (e : Sphere n)
    (h : γ 0 = proj n e) :
    ∃ Γ : C(unitInterval, Sphere n), proj n ∘ Γ = γ ∧ Γ 0 = e :=
  (proj_isCoveringMap n).exists_path_lifts γ e h
end SphereOddDegree
