-- Prove2me | solution 1 for Prove2MeBressoudGoulden.not_unimodal_of_dip
-- status  : ACCEPTED   (prove)
-- author  : @tbxy09
-- created : 2026-12-09T14:26:58.964046+00:00
-- url     : https://prove2.me/submissions/c7fd0b31-28c7-48a7-ab8c-83520c2c37f9

/-
Adapted from Yassine Smara's Apache-2.0 BressoudGoulden formalization.
Source: BressoudGoulden/Lemmas.lean, theorem not_unimodal_of_dip.
https://github.com/Krabs-dev/bressoud-goulden-lean
-/
import Definitions.hex_b3.hex_27.Def_Prove2MeBressoudGoulden

open Polynomial Prove2MeBressoudGoulden

theorem solution {p : ℕ[X]} (h₁ : p.coeff 11 < p.coeff 10)
    (h₂ : p.coeff 11 < p.coeff 12) : ¬ Unimodal p := by
  rintro ⟨c, increasing, decreasing⟩
  by_cases peak_after_dip : 11 ≤ c
  · exact absurd (increasing 10 11 (by omega) peak_after_dip) (by omega)
  · exact absurd (decreasing 11 12 (by omega) (by omega)) (by omega)

#print axioms solution
