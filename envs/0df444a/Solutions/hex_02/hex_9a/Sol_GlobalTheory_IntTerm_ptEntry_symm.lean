-- Prove2me | solution 1 for GlobalTheory.IntTerm.ptEntry_symm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:17.424127+00:00
-- url     : https://prove2.me/submissions/097d433b-87aa-4ea0-8a0d-200cc864206a

import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point

open Formalism.MainNotions.S

variable {E : Type} [Field E]

theorem solution : ∀ (bs : List (E × ℕ)) (a b : ℕ), ptEntry bs a b = ptEntry bs b a := by
  intro bs
  induction bs with
  | nil => intro a b; rfl
  | cons p bs ih =>
    obtain ⟨t, s⟩ := p
    intro a b
    rw [ptEntry, ptEntry, ih (a - s) (b - s), add_comm a b]
    simp only [and_comm]
