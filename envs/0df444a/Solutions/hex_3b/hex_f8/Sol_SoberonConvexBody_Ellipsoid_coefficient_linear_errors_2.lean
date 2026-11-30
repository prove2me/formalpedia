-- Prove2me | solution 2 for SoberonConvexBody.Ellipsoid.coefficient_linear_errors
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:40:39.829125+00:00
-- url     : https://prove2.me/submissions/6c0c7a91-eb92-49f6-add9-0c6281e14c0e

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
    |coeffA e u-1+2*inner Real (u : E4) (e (u : E4)-(u : E4))| ≤ 8*beta^2 ∧
    |coeffB e t u-inner Real (u : E4) t| ≤ 6*beta^2  := by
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
  set v := e.symm (u:SoberonConvexBody.Tensors.E4) with hv
  set w := e.symm t with hw
  set D : SoberonConvexBody.Tensors.E4 →ₗ[ℝ] SoberonConvexBody.Tensors.E4 := e.toLinearMap - LinearMap.id with hD
  have Dx : ∀ x, D x = e x - x := fun x => rfl
  have Db : ∀ x, norm (D x) ≤ beta * norm x := fun x => by rw [Dx]; exact he x
  have ev : (u:SoberonConvexBody.Tensors.E4) = v + D v := by
    rw [Dx, hv, e.apply_symm_apply]; abel
  have ew : t = w + D w := by
    rw [Dx, hw, e.apply_symm_apply]; abel
  have Dv : norm (D v) ≤ (1002/1000) * beta := by
    have := Db v
    have := mul_le_mul_of_nonneg_left vu hb0
    linarith
  have DDv : norm (D (D v)) ≤ (1002/1000) * beta^2 := by
    have := Db (D v)
    have := mul_le_mul_of_nonneg_left Dv hb0
    nlinarith
  have b2 : 0 ≤ beta^2 := sq_nonneg _
  constructor
  · unfold SoberonConvexBody.Ellipsoid.coeffA
    rw [← hv]
    have vv : v = (u:SoberonConvexBody.Tensors.E4) - D v := by rw [ev]; abel
    have e1 : norm v ^ 2 = 1 - 2 * inner ℝ (u:SoberonConvexBody.Tensors.E4) (D v) + norm (D v)^2 := by
      conv_lhs => rw [vv]
      rw [norm_sub_sq_real, un]; ring
    have e2 : D (D v) = D (u:SoberonConvexBody.Tensors.E4) - D v := by
      rw [← map_sub]; congr 1; rw [ev]; abel
    have e3 : norm v ^ 2 - 1 + 2 * inner ℝ (u:SoberonConvexBody.Tensors.E4) (e (u:SoberonConvexBody.Tensors.E4) - u)
        = 2 * inner ℝ (u:SoberonConvexBody.Tensors.E4) (D (D v)) + norm (D v)^2 := by
      rw [← Dx, e1, e2, inner_sub_right]; ring
    rw [e3]
    have i1 := abs_real_inner_le_norm (u:SoberonConvexBody.Tensors.E4) (D (D v))
    rw [un, one_mul] at i1
    obtain ⟨x1, y1⟩ := abs_le.1 (i1.trans DDv)
    have s : norm (D v)^2 ≤ ((1002/1000) * beta)^2 := pow_le_pow_left₀ (norm_nonneg _) Dv 2
    have s0 := sq_nonneg (norm (D v))
    rw [abs_le]
    constructor <;> nlinarith
  · unfold SoberonConvexBody.Ellipsoid.coeffB
    rw [← hv, ← hw]
    have e1 : inner ℝ v w - inner ℝ (u:SoberonConvexBody.Tensors.E4) t
        = - inner ℝ (D v) w - inner ℝ (u:SoberonConvexBody.Tensors.E4) (D w) := by
      conv_lhs => arg 2; arg 3; rw [ew]
      rw [inner_add_right]
      have : inner ℝ (u:SoberonConvexBody.Tensors.E4) w = inner ℝ v w + inner ℝ (D v) w := by
        conv_lhs => rw [ev]
        rw [inner_add_left]
      rw [this]; ring
    rw [e1]
    have Dw : norm (D w) ≤ beta * ((1002/1000) * beta) := (Db w).trans (mul_le_mul_of_nonneg_left wu hb0)
    have i1 := abs_real_inner_le_norm (D v) w
    have i2 := abs_real_inner_le_norm (u:SoberonConvexBody.Tensors.E4) (D w)
    rw [un, one_mul] at i2
    have j1 : norm (D v) * norm w ≤ ((1002/1000) * beta) * ((1002/1000) * beta) :=
      mul_le_mul Dv wu (norm_nonneg _) (by positivity)
    obtain ⟨x1, y1⟩ := abs_le.1 (i1.trans j1)
    obtain ⟨x2, y2⟩ := abs_le.1 (i2.trans Dw)
    rw [abs_le]
    constructor <;> nlinarith

