-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.ambientCharacter_angular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:56:01.090548+00:00
-- url     : https://prove2.me/submissions/0d1248cb-c1ee-4eff-9a1b-3b9492a7834c

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Theorems.hex_e2.hex_53.Thm_SoberonConvexBody_SphereGeometry_closedSign_pos_mul


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (I : Walsh4.Index) (r : Real) (hr : 0 < r)
    (x : E4) : ambientCharacter I (r • x) = ambientCharacter I x := by
  unfold ambientCharacter
  apply Finset.prod_congr rfl
  intro i _
  exact closedSign_pos_mul r (x i) hr
end SoberonConvexBody.Ellipsoid
