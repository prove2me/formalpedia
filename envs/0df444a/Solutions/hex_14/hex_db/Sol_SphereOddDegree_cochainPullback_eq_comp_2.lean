-- Prove2me | solution 2 for SphereOddDegree.cochainPullback_eq_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:55.44966+00:00
-- url     : https://prove2.me/submissions/ba59c714-729d-4f86-9113-9593c6ec9148

import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
variable {X Y : TopCat.{0}}
theorem solution (f : X ⟶ Y) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) Y n) :
    cochainPullback f n φ = (chainMapZMod2 f).f n ≫ φ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
