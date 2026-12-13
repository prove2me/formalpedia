-- Prove2me | solution 1 for ElliottHalberstam.norm_cpowPrim_succ_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:17:12.490269+00:00
-- url     : https://prove2.me/submissions/4141ca28-e639-43e7-af8d-935b03d0a23e

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds
import Theorems.hex_75.hex_26.Thm_ElliottHalberstam_norm_logPowCpow_sub_le

section
open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

section Main

variable {q : ℕ} [NeZero q]

theorem hasDerivAt_cpowPrim {s : ℂ} (hs1 : s ≠ 1) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (cpowPrim s) ((u : ℂ) ^ (-s)) u := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have h := (((hasDerivAt_id (u : ℂ)).cpow_const (c := 1 - s)
    (Or.inl (by simpa using hu))).comp_ofReal).div_const (1 - s)
  have e : (1 - s) * (u : ℂ) ^ (1 - s - 1) * 1 / (1 - s) = (u : ℂ) ^ (-s) := by
    rw [show (1 : ℂ) - s - 1 = -s by ring]; field_simp
  simp only [id_eq] at h
  rw [e] at h
  exact h

end Main

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖cpowPrim s ((n : ℝ) + 1) - cpowPrim s n - (n : ℂ) ^ (-s)‖ ≤ ‖s‖ / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun u : ℝ ↦ cpowPrim s u - (u : ℂ) * (n : ℂ) ^ (-s)) (s := Set.Icc (n : ℝ) (n + 1))
    (C := ‖s‖ / (n : ℝ) ^ 2)
    (fun u hu ↦ ((hasDerivAt_cpowPrim hs1 (hn0.trans_le hu.1)).sub
      (((hasDerivAt_id (u : ℂ)).comp_ofReal).mul_const _)).hasDerivWithinAt) ?_
    (convex_Icc _ _) (x := (n : ℝ)) (y := (n : ℝ) + 1) ⟨le_refl _, by linarith⟩
    ⟨by linarith, le_refl _⟩
  · have e : cpowPrim s ((n : ℝ) + 1) - cpowPrim s n - (n : ℂ) ^ (-s)
        = cpowPrim s ((n : ℝ) + 1) - (((n : ℝ) + 1 : ℝ) : ℂ) * (n : ℂ) ^ (-s)
          - (cpowPrim s n - ((n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
      push_cast; ring
    rw [e]
    simpa using key
  · intro u hu
    have h := norm_logPowCpow_sub_le 0 hs hn (x := (n : ℝ)) (y := u) ⟨le_refl _, by linarith⟩ hu
    simp only [logPowCpow, pow_zero, one_mul, Nat.cast_zero, zero_add, mul_one,
      Complex.ofReal_natCast] at h
    have hu' : ‖u - (n : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    have h0 : 0 ≤ ‖s‖ / (n : ℝ) ^ 2 := by positivity
    simp only [one_mul]
    exact h.trans (by nlinarith)
