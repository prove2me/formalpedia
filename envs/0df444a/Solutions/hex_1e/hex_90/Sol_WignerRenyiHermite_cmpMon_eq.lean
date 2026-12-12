-- Prove2me | solution 1 for WignerRenyiHermite.cmpMon_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:25:26.764472+00:00
-- url     : https://prove2.me/submissions/2e85bbe2-f83e-462a-9247-9510414a99b0

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_b0.hex_8f.Thm_WignerRenyiHermite_cmpNat_eq

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution {m1 m2 : Mon} (h : cmpMon m1 m2 = .eq) : m1 = m2 := by
  rcases m1 with ⟨a0, a1, a2, a3⟩
  rcases m2 with ⟨b0, b1, b2, b3⟩
  unfold cmpMon at h
  cases h0 : cmpNat a0 b0 <;> rw [h0] at h
  · cases h
  · cases h1 : cmpNat a1 b1 <;> rw [h1] at h
    · cases h
    · cases h2 : cmpNat a2 b2 <;> rw [h2] at h
      · cases h
      · have e0 := cmpNat_eq h0
        have e1 := cmpNat_eq h1
        have e2 := cmpNat_eq h2
        have e3 := cmpNat_eq h
        subst e0; subst e1; subst e2; subst e3; rfl
      · cases h
    · cases h
  · cases h
