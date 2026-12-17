-- Prove2me | solution 1 for Young.Hybrid.hasDerivAt_gammaFac_mul_gfL
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:02:36.313913+00:00
-- url     : https://prove2.me/submissions/f8ce85d0-140c-4c6e-8eb5-9e74ee28a6f4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_ab.hex_c1.Thm_Young_Hybrid_differentiableOn_digamma_rhp
import Theorems.hex_c2.hex_8a.Thm_Young_Hybrid_hasDerivAt_gammaFac
import Theorems.hex_03.hex_da.Thm_Young_Hybrid_isOpen_rhp
import Mathlib

/-!
# Derivatives of the gamma factor `γ_s(r)` (Theorem 1.5, stage A1)

For `0 < σ₀ ≤ σ ≤ 1/2` and all real `y`, `r` (with `s = σ + iy`):
`|∂_r^j γ_s(r)| ≤ C (1 + |y|)^5 (1 + |r|)^{2σ - 1 - j}` for `j ≤ 2`.

The proof writes `γ' = γ L` with `L = (i/2)(ψ(a₊) - ψ(b₊) - ψ(a₋) + ψ(b₋))`, where
`a₊ = (s + ir)/2`, `b₊ = (1 - s + ir)/2`, `a₋ = (s - ir)/2`, `b₋ = (1 - s - ir)/2`.
Each pair `a, b` differs by `s - 1/2`, and the segment between them stays at distance
`≥ (σ₀/4)(1 + |r|)/(1 + |y|)` from `0`; so the mean value theorem with `|ψ'(z)| ≪ 1/|z|`
bounds `L`, and `ψ'(z) = 1/z + O(|z|^{-2})` bounds `L'`.
-/

open Filter Topology Set Metric

namespace Young.Hybrid















/-! ### Distance from `0` along the segments -/











/-! ### Derivatives -/













theorem hasDerivAt_digamma_lin {c k w : ℂ} (h : 0 < ((c + w * k) / 2).re) :
    HasDerivAt (fun w ↦ Complex.digamma ((c + w * k) / 2))
      (deriv Complex.digamma ((c + w * k) / 2) * (k / 2)) w := by
  have hd := (differentiableOn_digamma_rhp.differentiableAt (isOpen_rhp.mem_nhds h)).hasDerivAt
  have := hd.comp w ((((hasDerivAt_id w).mul_const k).const_add c).div_const 2)
  convert this using 1 <;> first | rfl | (funext w; simp) | simp

/-- The four real parts are positive for real `w` when `0 < Re s < 1`. -/
theorem gf_re_pos {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
    0 < (s + (r : ℂ) * Complex.I).re ∧ 0 < (s + (r : ℂ) * -Complex.I).re ∧
    0 < (1 - s + (r : ℂ) * Complex.I).re ∧ 0 < (1 - s + (r : ℂ) * -Complex.I).re := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith



theorem hasDerivAt_gfL {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ gfL s r) (gfL' s r) r := by
  obtain ⟨p1, p2, p3, p4⟩ := gf_re_pos h0 h1 r
  have q : ∀ z : ℂ, 0 < z.re → 0 < (z / 2).re := fun z hz ↦ by simp; linarith
  have d1 := hasDerivAt_digamma_lin (c := s) (k := Complex.I) (w := r) (q _ p1)
  have d2 := hasDerivAt_digamma_lin (c := s) (k := -Complex.I) (w := r) (q _ p2)
  have d3 := hasDerivAt_digamma_lin (c := 1 - s) (k := Complex.I) (w := r) (q _ p3)
  have d4 := hasDerivAt_digamma_lin (c := 1 - s) (k := -Complex.I) (w := r) (q _ p4)
  have h := ((d1.sub d3).sub (d2.sub d4)).const_mul (Complex.I / 2)
  have e : gfL s = fun w ↦ Complex.I / 2 * (Complex.digamma ((s + w * Complex.I) / 2) -
      Complex.digamma ((1 - s + w * Complex.I) / 2) -
      (Complex.digamma ((s + w * -Complex.I) / 2) -
        Complex.digamma ((1 - s + w * -Complex.I) / 2))) := by
    ext w; simp only [gfL, mul_neg, ← sub_eq_add_neg]
  have h' : HasDerivAt (gfL s) (gfL' s r) r := by
    rw [e]
    convert h using 1
    all_goals try (with_reducible_and_instances rfl)
    simp only [gfL', mul_neg, ← sub_eq_add_neg]
    ring_nf
    rw [Complex.I_sq]
    ring
  exact h'.comp_ofReal



/-! ### Bounds for `L` and `L'` -/









/-! ### The derivative bounds -/





end Young.Hybrid



open Filter Topology Set Metric
open Young
open Young.Hybrid

theorem solution {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ gammaFac s r * gfL s r)
      (gammaFac s r * (gfL s r ^ 2 + gfL' s r)) r := by
  have := (hasDerivAt_gammaFac h0 h1 r).mul (hasDerivAt_gfL h0 h1 r)
  convert this using 1
  all_goals try (with_reducible_and_instances rfl)
  ring
