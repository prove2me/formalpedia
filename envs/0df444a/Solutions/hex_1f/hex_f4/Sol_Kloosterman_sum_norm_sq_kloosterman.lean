-- Prove2me | solution 1 for Kloosterman.sum_norm_sq_kloosterman
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:19:48.867179+00:00
-- url     : https://prove2.me/submissions/0b3016a2-9ebb-4e3e-a1a3-c745801f6d82

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments
import Theorems.hex_5f.hex_db.Thm_Kloosterman_sum_norm_sq_addChar

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
theorem solution :
    ∑ ab : ZMod q × ZMod q, ‖kloosterman ab.1 ab.2‖ ^ 2 = (q : ℝ) ^ 2 * q.totient := by
  have h := sum_norm_sq_addChar (q := q) (fun x : (ZMod q)ˣ ↦ (x : ZMod q))
    (fun x : (ZMod q)ˣ ↦ ((x⁻¹ : (ZMod q)ˣ) : ZMod q))
  have hc : (univ.filter fun st : (ZMod q)ˣ × (ZMod q)ˣ ↦ (st.1 : ZMod q) = st.2 ∧
      ((st.1⁻¹ : (ZMod q)ˣ) : ZMod q) = ((st.2⁻¹ : (ZMod q)ˣ) : ZMod q)).card = q.totient := by
    rw [← ZMod.card_units_eq_totient q, ← Finset.card_univ]
    refine (Finset.card_bij (fun x _ ↦ (x, x)) (fun x _ ↦ by simp) (fun _ _ _ _ h ↦ by simpa using h)
      fun st hst ↦ ⟨st.1, mem_univ _, ?_⟩).symm
    have := Units.ext (mem_filter.1 hst).2.1
    exact Prod.ext rfl this
  rw [hc] at h
  exact h
