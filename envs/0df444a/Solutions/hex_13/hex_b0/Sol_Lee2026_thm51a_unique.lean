-- Prove2me | solution 1 for Lee2026.thm51a_unique
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:10:58.443846+00:00
-- url     : https://prove2.me/submissions/ac92b161-c6bb-442e-a439-e78ed91987f8

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

open Lee2026 RealInnerProductSpace

theorem solution {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    {xb : EuclideanSpace ℝ (Fin n)} (hxb : xb ∈ X0) (hfeas : Feasible E h xb) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ orthant d)
    (hval : dualFun X0 hX0 c E h (slackZero (h - E xb) y) = ⟪c, xb⟫)
    (hR : slackZero (h - E xb) y ∈ regionR X0 c E xb) :
    ∀ x ∈ convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))), Feasible E h x →
      (∀ x' ∈ convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))), Feasible E h x' → ⟪c, x⟫ ≤ ⟪c, x'⟫) → x = xb := by
  intro x hx hfx hopt
  let u := slackZero (h - E xb) y
  have hu_orth : u ∈ orthant d := hR.1
  have hcx_le : ⟪c, x⟫ ≤ ⟪c, xb⟫ := hopt xb (subset_convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))) hxb) hfeas
  have hu_hx_le : ⟪u, h⟫ - ⟪u, E x⟫ ≤ 0 := by
    rw [← inner_sub_right, PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ => ?_
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hfx i)) (hu_orth i)
  have hm_le_xb : X0.inf' hX0 (fun z => ⟪c, z⟫ - ⟪u, E z⟫) ≤ ⟪c, xb⟫ - ⟪u, E xb⟫ :=
    Finset.inf'_le (fun z => ⟪c, z⟫ - ⟪u, E z⟫) hxb
  have h_uh_eq : ⟪u, h⟫ = ⟪u, E xb⟫ := by
    have hu_hxb_le : ⟪u, h⟫ - ⟪u, E xb⟫ ≤ 0 := by
      rw [← inner_sub_right, PiLp.inner_apply]
      refine Finset.sum_nonpos fun i _ => ?_
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hfeas i)) (hu_orth i)
    have hval' : ⟪u, h⟫ + X0.inf' hX0 (fun z => ⟪c, z⟫ - ⟪u, E z⟫) = ⟪c, xb⟫ := hval
    linarith
  have h_diff_le : ⟪c, x⟫ - ⟪u, E x⟫ ≤ ⟪c, xb⟫ - ⟪u, E xb⟫ := by
    linarith
  rw [Finset.mem_convexHull] at hx
  obtain ⟨w, hw_nonneg, hw_sum, hcm⟩ := hx
  have hx_eq : x = ∑ z ∈ X0, w z • z := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 X0 id hw_sum]
    rfl
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ⟪c, z - xb⟫ - ⟪u, E (z - xb)⟫
  have hf_nonneg : ∀ z ∈ X0, 0 ≤ w z * f z := by
    intro z hz
    by_cases hzx : z = xb
    · subst hzx
      simp [f]
    · exact mul_nonneg (hw_nonneg z hz) (le_of_lt (hR.2 z hz hzx))
  have hsum_le : ∑ z ∈ X0, w z * f z ≤ 0 := by
    have hsum_eq : ∑ z ∈ X0, w z * f z = (⟪c, x⟫ - ⟪u, E x⟫) - (⟪c, xb⟫ - ⟪u, E xb⟫) := by
      calc ∑ z ∈ X0, w z * f z
          = ∑ z ∈ X0, (w z * (⟪c, z⟫ - ⟪u, E z⟫) - w z * (⟪c, xb⟫ - ⟪u, E xb⟫)) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              dsimp [f]
              rw [inner_sub_right, map_sub, inner_sub_right]
              ring
        _ = ∑ z ∈ X0, w z * (⟪c, z⟫ - ⟪u, E z⟫) - (∑ z ∈ X0, w z) * (⟪c, xb⟫ - ⟪u, E xb⟫) := by
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (⟪c, x⟫ - ⟪u, E x⟫) - (⟪c, xb⟫ - ⟪u, E xb⟫) := by
              rw [hw_sum, one_mul]
              congr 1
              rw [hx_eq, map_sum, inner_sum, inner_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [map_smul, inner_smul_right, inner_smul_right]
              ring
    linarith
  have hsum_zero : ∑ z ∈ X0, w z * f z = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hf_nonneg)
  have hterm_zero : ∀ z ∈ X0, w z * f z = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hf_nonneg).mp hsum_zero
  have hw_zero : ∀ z ∈ X0, z ≠ xb → w z = 0 := by
    intro z hz hzx
    have := hterm_zero z hz
    have hpos : f z ≠ 0 := ne_of_gt (hR.2 z hz hzx)
    exact (mul_eq_zero.mp this).resolve_right hpos
  have hw_xb : w xb = 1 := by
    have hsum_split : ∑ z ∈ X0, w z = w xb :=
      Finset.sum_eq_single_of_mem xb hxb hw_zero
    linarith
  calc x = ∑ z ∈ X0, w z • z := hx_eq
    _ = w xb • xb := by
          refine Finset.sum_eq_single_of_mem xb hxb fun z hz hzx => ?_
          rw [hw_zero z hz hzx, zero_smul]
    _ = xb := by rw [hw_xb, one_smul]
