-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.radial_equation
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:35.656662+00:00
-- url     : https://prove2.me/submissions/482b90dd-2332-49ad-bab8-a02640417c62

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Mathlib
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4) (u : UnitSphere) (r : Real) :
    norm (e.symm (r • (u : E4)+t))^2 =
      coeffA e u*r^2+2*coeffB e t u*r+coeffC e t  := by
  unfold SoberonConvexBody.Ellipsoid.coeffA SoberonConvexBody.Ellipsoid.coeffB SoberonConvexBody.Ellipsoid.coeffC
  rw [map_add, map_smul, norm_add_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

