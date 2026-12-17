-- Prove2me | solution 1 for Liu2026.tdown_eq
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T14:42:47.340475+00:00
-- url     : https://prove2.me/submissions/0592d9e4-5e1b-4ea1-b55a-37c9aaad35c3

import Theorems.hex_04.hex_28.Thm_Liu2026_opsys_anticlique
import Theorems.hex_8e.hex_61.Thm_Liu2026_tdown_le
import Theorems.hex_c3.hex_3f.Thm_Liu2026_diag_opsys
import Theorems.hex_5b.hex_19.Thm_Liu2026_diag_finrank
import Theorems.hex_b3.hex_04.Thm_Liu2026_diag_no_anticlique
import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
open Liu2026

open Matrix


theorem solution (n : ℕ) (hn : 1 ≤ n) : Tdown n 1 = n := by
  refine le_antisymm (tdown_le n) ?_
  let S := {d : ℕ | ∃ V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
    IsOpSys V ∧ Module.finrank ℂ V = d ∧ ∀ P, ¬ IsAnticlique 2 V P}
  have hs : S.Nonempty := ⟨n,diagAlg n,diag_opsys n,diag_finrank n,diag_no_anticlique n⟩
  change n ≤ sInf S
  apply le_csInf hs
  rintro d ⟨V,hV,rfl,h⟩
  by_contra! hd
  obtain ⟨P,hP⟩ := opsys_anticlique n V hV hd
  exact h P hP

