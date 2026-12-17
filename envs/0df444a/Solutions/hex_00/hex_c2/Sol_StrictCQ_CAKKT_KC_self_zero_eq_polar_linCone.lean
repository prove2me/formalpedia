-- Prove2me | solution 1 for StrictCQ.CAKKT.KC_self_zero_eq_polar_linCone
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T05:55:48.17758+00:00
-- url     : https://prove2.me/submissions/c0f01ece-a2fb-41d0-9fe6-ef91f871f377

import Mathlib
import Definitions.hex_24.hex_c2.Def_StrictCQ_CAKKT_Setting
import Definitions.hex_de.hex_60.Def_StrictCQ_CAKKT_Conditions
import Theorems.hex_34.hex_af.Thm_StrictCQ_AGP_kkt_iff_neg_gradient_mem_polar

open Filter Topology
open scoped InnerProductSpace

namespace KCPolarAux

/-- The gradient of the linear functional `x ↦ ⟪a, x⟫` is `a`. -/
lemma gradient_inner_const {n : ℕ} (a xs : EuclideanSpace ℝ (Fin n)) :
    gradient (fun x : EuclideanSpace ℝ (Fin n) => (innerSL ℝ a) x) xs = a := by
  refine ext_inner_right ℝ (fun y => ?_)
  rw [inner_gradient_left, (innerSL ℝ a).fderiv]
  simp

end KCPolarAux

open KCPolarAux in
theorem solution {n m p : ℕ} (C : StrictCQ.CAKKT.Constraints n m p)
    {xs : EuclideanSpace ℝ (Fin n)} (hxs : xs ∈ C.feasible) :
    C.KC xs xs 0 = StrictCQ.AGP.polar (C.linCone xs) := by
  ext w
  constructor
  · -- a multiplier combination is in the polar of the linearized cone
    rintro ⟨lam, mu, hmu, hinact, -, rfl⟩ d ⟨hdh, hdg⟩
    rw [inner_add_left, sum_inner, sum_inner]
    have h1 : ∑ i, ⟪lam i • gradient (C.h i) xs, d⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [real_inner_smul_left, hdh i, mul_zero]
    have h2 : ∑ j, ⟪mu j • gradient (C.g j) xs, d⟫_ℝ ≤ 0 := by
      refine Finset.sum_nonpos (fun j _ => ?_)
      rw [real_inner_smul_left]
      by_cases hj : C.g j xs = 0
      · exact mul_nonpos_of_nonneg_of_nonpos (hmu j) (hdg j hj)
      · rw [hinact j hj, zero_mul]
    linarith
  · -- the polar is contained in the multiplier cone: Theorem 4.2 for a linear objective
    intro hw
    let C' : StrictCQ.AGP.Constraints n m p := ⟨C.h, C.g⟩
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (innerSL ℝ (-w)) x
    have hgrad : gradient f xs = -w := gradient_inner_const (-w) xs
    have hfeas : xs ∈ C'.feasible := hxs
    have hpol : -gradient f xs ∈ StrictCQ.AGP.polar (C'.linCone xs) := by
      rw [hgrad, neg_neg]
      exact hw
    obtain ⟨lam, mu, hmu, hinact, hsum⟩ :=
      (StrictCQ.AGP.kkt_iff_neg_gradient_mem_polar C' f xs hfeas).mp hpol
    refine ⟨lam, mu, hmu, hinact, ?_, ?_⟩
    · have e1 : ∀ i, |lam i * C.h i xs| = 0 := fun i => by rw [hxs.1 i, mul_zero, abs_zero]
      have e2 : ∀ j, |mu j * C.g j xs| = 0 := fun j => by
        by_cases hj : C.g j xs = 0
        · rw [hj, mul_zero, abs_zero]
        · rw [hinact j hj, zero_mul, abs_zero]
      simp [e1, e2]
    · rw [hgrad] at hsum
      change -w + ∑ i, lam i • gradient (C.h i) xs + ∑ j, mu j • gradient (C.g j) xs = 0 at hsum
      rw [add_assoc] at hsum
      exact (neg_add_eq_zero.mp hsum)
