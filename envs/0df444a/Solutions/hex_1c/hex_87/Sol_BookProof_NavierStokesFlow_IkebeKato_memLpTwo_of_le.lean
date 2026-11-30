-- Prove2me | solution 1 for BookProof.NavierStokesFlow.IkebeKato.memLpTwo_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-05T05:26:32.262833+00:00
-- url     : https://prove2.me/submissions/63239759-08ba-46a0-8a48-dca25c545be3

import Mathlib
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa

set_option autoImplicit false

open BookProof.ChapterContinuityUnitaryInfinite BookProof.NavierStokesFlow.DiagonalEsa BookProof.NavierStokesFlow.JacobiDeficiency BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato LpNat BookProof.FarisLavine ENNReal in
theorem solution {ι : Type*} (f : L2I ι) {g : ι → ℂ} (h : ∀ k, ‖g k‖ ≤ ‖(f : ι → ℂ) k‖) :
    Memℓp g 2 := by
  exact Memℓp.mono' f.2 h
