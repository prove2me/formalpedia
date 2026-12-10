-- Prove2me | solution 1 for JezernikReineke2026.epsOpt_irrational
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:26:38.200879+00:00
-- url     : https://prove2.me/submissions/df89b00d-f1fd-4720-93b7-f36fabfffdf2

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

open Module Filter Topology
open JezernikReineke2026

theorem solution (k : ℕ) (hk : 2 ≤ k) : Irrational (epsOpt k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hnat : Irrational (Real.sqrt (((j + 2) ^ 2 - 2 * (j + 2) + 5 : ℕ) : ℝ)) := by
    rw [irrational_sqrt_natCast_iff]
    rintro ⟨m, hm⟩
    have e : (j + 2) ^ 2 - 2 * (j + 2) + 5 = (j + 1) ^ 2 + 4 := by
      have : 2 * (j + 2) ≤ (j + 2) ^ 2 := by nlinarith
      zify [this]; ring
    rw [e] at hm
    have h1 : j + 1 < m := by nlinarith
    have h2 : j + 2 ≤ m := h1
    have hj : j = 0 := by nlinarith
    subst hj
    have : m ≤ 2 := by nlinarith
    have : m = 2 := by omega
    subst this
    omega
  have e2 : (((j + 2 : ℕ) : ℝ)) ^ 2 - 2 * ((j + 2 : ℕ) : ℝ) + 5 = (((j + 2) ^ 2 - 2 * (j + 2) + 5 : ℕ) : ℝ) := by
    have : 2 * (j + 2) ≤ (j + 2) ^ 2 := by nlinarith
    push_cast [Nat.cast_sub this]; ring
  unfold epsOpt
  rw [e2]
  have := ((Irrational.ratCast_sub (q := ((j+2 : ℕ) + 1 : ℚ)) hnat))
  have h3 : Irrational ((((j + 2 : ℕ) : ℝ) + 1) - Real.sqrt (((j + 2) ^ 2 - 2 * (j + 2) + 5 : ℕ) : ℝ)) := by
    have := hnat.neg.add_ratCast (((j + 2 : ℕ) + 1 : ℚ))
    convert this using 1; push_cast; ring
  have h4 := h3.div_natCast (m := 2) (by norm_num)
  simpa using h4
