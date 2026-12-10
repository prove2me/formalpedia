-- Prove2me | solution 1 for GlobalTheory.PhiTLat.locS_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:26:40.148353+00:00
-- url     : https://prove2.me/submissions/23770ed8-cfe6-4ef5-bb3f-2eae51fc78ec

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat

theorem solution {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] (S : Submonoid R) {M M₁ : Submodule R W}
    (h : M ≤ Formalism.HermitianLatticesTheory.locS S M₁) : Formalism.HermitianLatticesTheory.locS S M ≤ Formalism.HermitianLatticesTheory.locS S M₁ := by
  rintro x ⟨s, hs, hx⟩
  obtain ⟨t, ht, htx⟩ := h hx
  exact ⟨t * s, S.mul_mem ht hs, by rw [mul_smul]; exact htx⟩
