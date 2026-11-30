-- Prove2me | solution 2 for SoberonConvexBody.Ellipsoid.coefficient_bounds
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:40:39.180318+00:00
-- url     : https://prove2.me/submissions/950abe92-35a2-47e4-b580-240c03000994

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
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4) (beta : Real)
    (hb0 : 0 ≤ beta) (hb : beta ≤ 1/800)
    (he : forall x, norm (e x-x) ≤ beta*norm x) (ht : norm t ≤ beta)
    (u : UnitSphere) :
    |coeffA e u-1| ≤ 8*beta ∧ |coeffB e t u| ≤ 8*beta ∧
      0 ≤ coeffC e t ∧ coeffC e t ≤ (8*beta)^2  := by
  have inv : ∀ y : SoberonConvexBody.Tensors.E4, norm (e.symm y - y) ≤ beta * norm (e.symm y) := by
    intro y
    have := he (e.symm y)
    rwa [e.apply_symm_apply, norm_sub_rev] at this
  have sz : ∀ y : SoberonConvexBody.Tensors.E4, norm (e.symm y) ≤ (1002/1000) * norm y ∧ (998/1000) * norm y ≤ norm (e.symm y) := by
    intro y
    have h := inv y
    have h1 := abs_norm_sub_norm_le (e.symm y) y
    obtain ⟨l, r⟩ := abs_le.1 (h1.trans h)
    have n0 := norm_nonneg (e.symm y)
    have n1 := norm_nonneg y
    have q : beta * norm (e.symm y) ≤ norm (e.symm y) / 800 := by
      have := mul_le_mul_of_nonneg_right hb n0; linarith
    constructor <;> linarith
  have un : norm (u : SoberonConvexBody.Tensors.E4) = 1 := SoberonConvexBody.SphereGeometry.norm_coe u
  have vu : norm (e.symm (u:SoberonConvexBody.Tensors.E4)) ≤ 1002/1000 := by
    have := (sz u).1; rw [un] at this; linarith
  have vl : 998/1000 ≤ norm (e.symm (u:SoberonConvexBody.Tensors.E4)) := by
    have := (sz u).2; rw [un] at this; linarith
  have wu : norm (e.symm t) ≤ (1002/1000) * beta := by
    have := (sz t).1; nlinarith
  have dv : norm (e.symm (u:SoberonConvexBody.Tensors.E4) - u) ≤ (1002/1000) * beta := by
    have := inv u
    have := mul_le_mul_of_nonneg_left vu hb0
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SoberonConvexBody.Ellipsoid.coeffA
    have h1 := abs_norm_sub_norm_le (e.symm (u:SoberonConvexBody.Tensors.E4)) u
    rw [un] at h1
    have h2 := abs_le.1 (h1.trans dv)
    have n0 := norm_nonneg (e.symm (u:SoberonConvexBody.Tensors.E4))
    rw [abs_le]
    constructor <;> nlinarith [h2.1, h2.2]
  · unfold SoberonConvexBody.Ellipsoid.coeffB
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := mul_le_mul vu wu (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1002/1000)
    nlinarith
  · unfold SoberonConvexBody.Ellipsoid.coeffC; positivity
  · unfold SoberonConvexBody.Ellipsoid.coeffC
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

