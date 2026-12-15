-- Prove2me | solution 1 for ElliottHalberstam.psiMod_eq_sum_characters
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:34.411791+00:00
-- url     : https://prove2.me/submissions/b4c8ccfb-b14d-45b3-9411-8425092614d7

import Mathlib
import Definitions.hex_56.hex_e8.Def_EH_BasicMore
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion
import Theorems.hex_e8.hex_77.Thm_ElliottHalberstam_totient_mul_psiMod

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (psiMod x q a : ℂ) =
      (∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChar x χ) / q.totient := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  rw [← totient_mul_psiMod, mul_div_cancel_left₀ _ hφ]
