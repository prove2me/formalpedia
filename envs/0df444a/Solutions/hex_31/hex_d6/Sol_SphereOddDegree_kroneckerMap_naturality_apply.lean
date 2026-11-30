-- Prove2me | solution 1 for SphereOddDegree.kroneckerMap_naturality_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:08:37.35613+00:00
-- url     : https://prove2.me/submissions/4febe231-9db1-4228-9a1e-98d106a73c73

import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Theorems.hex_39.hex_75.Thm_SphereOddDegree_kroneckerMap_naturality

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
variable {X Y : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution (f : X ⟶ Y) (n : ℕ) (a : cohomologyZMod2 Y n) :
    (kroneckerMap X n).hom ((cohPullback f n).hom a)
      = ((kroneckerMap Y n).hom a).comp (homologyPushZMod2 f n).hom := by
  have h := kroneckerMap_naturality f n
  have happ := congrArg (fun m : cohomologyZMod2 Y n ⟶ homologyDualZMod2 X n => m.hom a) h
  have hcomp : (cohPullback f n ≫ kroneckerMap X n).hom a
      = (kroneckerMap X n).hom ((cohPullback f n).hom a) := rfl
  have hcomp2 : (kroneckerMap Y n ≫ homologyDualMap f n).hom a
      = ((kroneckerMap Y n).hom a).comp (homologyPushZMod2 f n).hom := rfl
  exact hcomp.symm.trans (happ.trans hcomp2)
end SphereOddDegree
