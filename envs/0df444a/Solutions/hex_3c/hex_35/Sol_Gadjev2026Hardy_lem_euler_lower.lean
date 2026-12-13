-- Prove2me | solution 1 for Gadjev2026Hardy.lem_euler_lower
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T22:36:31.243537+00:00
-- url     : https://prove2.me/submissions/3da3cb70-74a9-4740-a283-984c652bd5d6

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib
set_option autoImplicit false

namespace Gadjev2026Hardy
open Finset Real Filter

theorem hasDerivAt_rpow_q (x r : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ r) (r * (x ^ r / x)) x := by
  have := Real.hasDerivAt_rpow_const (x := x) (p := r) (Or.inl hx.ne')
  rwa [Real.rpow_sub_one hx.ne'] at this

theorem hasDerivAt_Gl (q x : ℝ) (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -(q * (Real.log t ^ 2 + 2 * q ^ 2) / t ^ (1 / q)))
      ((Real.log x ^ 2 - 2 * q * Real.log x + 2 * q ^ 2) / x ^ (1 + 1 / q)) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have hN : HasDerivAt (fun t : ℝ => q * (Real.log t ^ 2 + 2 * q ^ 2))
      (q * (2 * Real.log x * x⁻¹)) x := by
    refine (((hl.pow 2).add_const (2 * q ^ 2)).const_mul q).congr_deriv ?_
    simp
  have hD := hasDerivAt_rpow_q x (1 / q) hx
  have hy : 0 < x ^ (1 / q) := Real.rpow_pos_of_pos hx _
  refine ((hN.div hD hy.ne').neg).congr_deriv ?_
  rw [Real.rpow_add hx, Real.rpow_one]
  field_simp
  ring

theorem hasDerivAt_gl (q x : ℝ) (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2) / t ^ (1 + 1 / q))
      ((2 * Real.log x - 2 * q - (1 + 1 / q) * (Real.log x ^ 2 - 2 * q * Real.log x + 2 * q ^ 2))
        / (x * x ^ (1 + 1 / q))) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have hN : HasDerivAt (fun t : ℝ => Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2)
      (2 * Real.log x * x⁻¹ - 2 * q * x⁻¹) x := by
    refine (((hl.pow 2).sub (hl.const_mul (2 * q))).add_const (2 * q ^ 2)).congr_deriv ?_
    simp
  have hD := hasDerivAt_rpow_q x (1 + 1 / q) hx
  have hy : 0 < x ^ (1 + 1 / q) := Real.rpow_pos_of_pos hx _
  refine (hN.div hD hy.ne').congr_deriv ?_
  field_simp

theorem hasDerivAt_gl2 (q x : ℝ) (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ =>
        (2 * Real.log t - 2 * q - (1 + 1 / q) * (Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2))
          / (t * t ^ (1 + 1 / q)))
      ((2 - (1 + 1 / q) * (2 * Real.log x - 2 * q) - (2 + 1 / q) *
          (2 * Real.log x - 2 * q - (1 + 1 / q) * (Real.log x ^ 2 - 2 * q * Real.log x + 2 * q ^ 2)))
        / (x * x * x ^ (1 + 1 / q))) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have hM : HasDerivAt (fun t : ℝ =>
      2 * Real.log t - 2 * q - (1 + 1 / q) * (Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2))
      ((2 - (1 + 1 / q) * (2 * Real.log x - 2 * q)) * x⁻¹) x := by
    refine (((hl.const_mul 2).sub_const (2 * q)).sub
      ((((hl.pow 2).sub (hl.const_mul (2 * q))).add_const (2 * q ^ 2)).const_mul (1 + 1 / q))).congr_deriv ?_
    simp; ring
  have hD : HasDerivAt (fun t : ℝ => t * t ^ (1 + 1 / q))
      (1 * x ^ (1 + 1 / q) + x * ((1 + 1 / q) * (x ^ (1 + 1 / q) / x))) x :=
    (hasDerivAt_id x).mul (hasDerivAt_rpow_q x (1 + 1 / q) hx)
  have hy : 0 < x ^ (1 + 1 / q) := Real.rpow_pos_of_pos hx _
  refine (hM.div hD (by positivity)).congr_deriv ?_
  field_simp
  ring

theorem gl2_pos (q L : ℝ) (hq : 1 < q) :
    0 < 2 - (1 + 1 / q) * (2 * L - 2 * q) - (2 + 1 / q) *
          (2 * L - 2 * q - (1 + 1 / q) * (L ^ 2 - 2 * q * L + 2 * q ^ 2)) := by
  have hq0 : 0 < q := by linarith
  have key : q ^ 2 * (2 - (1 + 1 / q) * (2 * L - 2 * q) - (2 + 1 / q) *
          (2 * L - 2 * q - (1 + 1 / q) * (L ^ 2 - 2 * q * L + 2 * q ^ 2)))
      = (q + 1) * (2 * q + 1) * L ^ 2 - 2 * q * (3 * q + 2 + (q + 1) * (2 * q + 1)) * L
        + (2 * q ^ 2 + 2 * q ^ 2 * (3 * q + 2) + 2 * q ^ 2 * (q + 1) * (2 * q + 1)) := by
    field_simp; ring
  have hA : 0 < (q + 1) * (2 * q + 1) := by positivity
  have hpos : 0 < (q + 1) * (2 * q + 1) * L ^ 2 - 2 * q * (3 * q + 2 + (q + 1) * (2 * q + 1)) * L
        + (2 * q ^ 2 + 2 * q ^ 2 * (3 * q + 2) + 2 * q ^ 2 * (q + 1) * (2 * q + 1)) := by
    have e : (q + 1) * (2 * q + 1) * ((q + 1) * (2 * q + 1) * L ^ 2
        - 2 * q * (3 * q + 2 + (q + 1) * (2 * q + 1)) * L
        + (2 * q ^ 2 + 2 * q ^ 2 * (3 * q + 2) + 2 * q ^ 2 * (q + 1) * (2 * q + 1)))
        = ((q + 1) * (2 * q + 1) * L - q * (2 * q ^ 2 + 6 * q + 3)) ^ 2
          + q ^ 2 * (4 * q ^ 4 + 12 * q ^ 3 + 8 * q ^ 2 - 1) := by ring
    have hc : 0 < q ^ 2 * (4 * q ^ 4 + 12 * q ^ 3 + 8 * q ^ 2 - 1) := by
      have h1 : 1 < q ^ 2 := by nlinarith
      have h4 : 0 < q ^ 3 := by positivity
      have h5 : 0 < q ^ 4 := by positivity
      exact mul_pos (by positivity) (by nlinarith)
    have : 0 < (q + 1) * (2 * q + 1) * ((q + 1) * (2 * q + 1) * L ^ 2
        - 2 * q * (3 * q + 2 + (q + 1) * (2 * q + 1)) * L
        + (2 * q ^ 2 + 2 * q ^ 2 * (3 * q + 2) + 2 * q ^ 2 * (q + 1) * (2 * q + 1))) := by
      rw [e]; nlinarith [sq_nonneg ((q + 1) * (2 * q + 1) * L - q * (2 * q ^ 2 + 6 * q + 3))]
    exact pos_of_mul_pos_right this hA.le
  rw [← key] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

theorem gd_strictMono (q : ℝ) (hq : 1 < q) :
    StrictMonoOn (fun t : ℝ =>
        (2 * Real.log t - 2 * q - (1 + 1 / q) * (Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2))
          / (t * t ^ (1 + 1 / q))) (Set.Ioi 0) := by
  have hq0 : 0 < q := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_gl2 q x hq0 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : (0 : ℝ) < x := hx
    rw [(hasDerivAt_gl2 q x hq0 hx0).deriv]
    have hy : 0 < x ^ (1 + 1 / q) := Real.rpow_pos_of_pos hx0 _
    exact div_pos (gl2_pos q _ hq) (by positivity)

theorem step_lower (q a : ℝ) (hq : 1 < q) (ha : 0 < a) :
    -(q * (Real.log (a + 1) ^ 2 + 2 * q ^ 2) / (a + 1) ^ (1 / q))
        - -(q * (Real.log a ^ 2 + 2 * q ^ 2) / a ^ (1 / q)) <
      ((Real.log a ^ 2 - 2 * q * Real.log a + 2 * q ^ 2) / a ^ (1 + 1 / q) +
        (Real.log (a + 1) ^ 2 - 2 * q * Real.log (a + 1) + 2 * q ^ 2) / (a + 1) ^ (1 + 1 / q)) / 2 := by
  have hq0 : 0 < q := by linarith
  set g := fun t : ℝ => (Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2) / t ^ (1 + 1 / q) with hg
  set G := fun t : ℝ => -(q * (Real.log t ^ 2 + 2 * q ^ 2) / t ^ (1 / q)) with hG
  set gd := fun t : ℝ =>
    (2 * Real.log t - 2 * q - (1 + 1 / q) * (Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2))
      / (t * t ^ (1 + 1 / q)) with hgd
  change G (a + 1) - G a < (g a + g (a + 1)) / 2
  set φ := fun t : ℝ => G t - (t - a) * (g a + g t) / 2 with hφ
  set φd := fun t : ℝ => g t - (1 * (g a + g t) + (t - a) * gd t) / 2 with hφd
  have hφder : ∀ t, 0 < t → HasDerivAt φ (φd t) t := by
    intro t ht
    have h1 := hasDerivAt_Gl q t hq0 ht
    have h2 := hasDerivAt_gl q t hq0 ht
    have h3 : HasDerivAt (fun s : ℝ => (s - a) * (g a + g s)) (1 * (g a + g t) + (t - a) * gd t) t :=
      ((hasDerivAt_id t).sub_const a).mul (h2.const_add (g a))
    exact (h1.sub (h3.div_const 2))
  have hneg : ∀ t, a < t → φd t < 0 := by
    intro t hat
    have ht0 : 0 < t := by linarith
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope g gd hat
      (fun x hx => (hasDerivAt_gl q x hq0 (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => hasDerivAt_gl q x hq0 (by linarith [hx.1]))
    have hc0 : 0 < c := by linarith [hc.1]
    have hlt : gd c < gd t := gd_strictMono q hq hc0 ht0 hc.2
    have hpos : 0 < t - a := by linarith
    have : g t - g a < (t - a) * gd t := by
      rw [hcs, div_lt_iff₀ hpos] at hlt; linarith
    simp only [hφd]; linarith
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope φ φd (by linarith : a < a + 1)
    (fun x hx => (hφder x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => hφder x (by linarith [hx.1]))
  have h := hneg c hc.1
  rw [hcs, show a + 1 - a = 1 by ring, div_one] at h
  simp only [hφ] at h
  linarith

theorem lem_euler_lower_arch {p : ℝ} (hp : 2 < p) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    conjExp p * (Real.log i ^ 2 + 2 * conjExp p ^ 2) / (i : ℝ) ^ (1 / conjExp p) +
        (Real.log i ^ 2 - 2 * conjExp p * Real.log i + 2 * conjExp p ^ 2) /
          (2 * (i : ℝ) ^ (1 + 1 / conjExp p)) -
        conjExp p * (Real.log n ^ 2 + 2 * conjExp p ^ 2) / (n : ℝ) ^ (1 / conjExp p) <
      ∑ k ∈ Icc i n, (Real.log k ^ 2 - 2 * conjExp p * Real.log k + 2 * conjExp p ^ 2) /
        (k : ℝ) ^ (1 + 1 / conjExp p) := by
  set q := conjExp p with hqdef
  have hq : 1 < q := by
    rw [hqdef]; unfold conjExp
    rw [one_lt_div (by linarith)]; linarith
  have hq0 : 0 < q := by linarith
  set g := fun t : ℝ => (Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2) / t ^ (1 + 1 / q) with hg
  set G := fun t : ℝ => -(q * (Real.log t ^ 2 + 2 * q ^ 2) / t ^ (1 / q)) with hG
  have hsum : ∀ m, i ≤ m → G m - G i + g i / 2 + g m / 2 ≤ ∑ k ∈ Icc i m, g k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have := step_lower q m hq hm0
      push_cast
      change G ((m : ℝ) + 1) - G i + g i / 2 + g ((m : ℝ) + 1) / 2 ≤ _ + g ((m : ℝ) + 1)
      have h2 : G ((m : ℝ) + 1) - G m < (g m + g ((m : ℝ) + 1)) / 2 := this
      linarith
  have hgn : 0 < g n := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hy := Real.rpow_pos_of_pos hn0 (1 + 1 / q)
    have hquad : 0 < Real.log n ^ 2 - 2 * q * Real.log n + 2 * q ^ 2 := by
      nlinarith [sq_nonneg (Real.log n - q), sq_pos_of_pos hq0]
    exact div_pos hquad hy
  have h := hsum n hin
  have e1 : q * (Real.log i ^ 2 + 2 * q ^ 2) / (i : ℝ) ^ (1 / q) = -G i := by simp only [hG, neg_neg]
  have e2 : (Real.log i ^ 2 - 2 * q * Real.log i + 2 * q ^ 2) / (2 * (i : ℝ) ^ (1 + 1 / q)) = g i / 2 := by
    simp only [hg]; rw [div_div, mul_comm ((i : ℝ) ^ (1 + 1 / q)) 2]
  have e3 : q * (Real.log n ^ 2 + 2 * q ^ 2) / (n : ℝ) ^ (1 / q) = -G n := by simp only [hG, neg_neg]
  rw [e1, e2, e3]
  change _ < ∑ k ∈ Icc i n, g k
  linarith

end Gadjev2026Hardy

open Finset Real Filter

open Gadjev2026Hardy in
theorem solution {p : ℝ} (hp : 2 < p) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    conjExp p * (Real.log i ^ 2 + 2 * conjExp p ^ 2) / (i : ℝ) ^ (1 / conjExp p) +
        (Real.log i ^ 2 - 2 * conjExp p * Real.log i + 2 * conjExp p ^ 2) /
          (2 * (i : ℝ) ^ (1 + 1 / conjExp p)) -
        conjExp p * (Real.log n ^ 2 + 2 * conjExp p ^ 2) / (n : ℝ) ^ (1 / conjExp p) <
      ∑ k ∈ Icc i n, (Real.log k ^ 2 - 2 * conjExp p * Real.log k + 2 * conjExp p ^ 2) /
        (k : ℝ) ^ (1 + 1 / conjExp p) :=
  Gadjev2026Hardy.lem_euler_lower_arch hp hi hin
