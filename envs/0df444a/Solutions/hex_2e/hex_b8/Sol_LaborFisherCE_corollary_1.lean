-- Prove2me | solution 1 for LaborFisherCE.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T03:13:39.998097+00:00
-- url     : https://prove2.me/submissions/97c13846-b1fe-41ea-a77b-4732faef25e8

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_ef.hex_0c.Def_LaborFisherCE_Preferences
import Theorems.hex_60.hex_f4.Thm_LaborFisherCE_theorem_9
import Theorems.hex_4c.hex_e1.Thm_LaborFisherCE_theorem_6

open LaborFisherCE

theorem solution {n m k : ℕ} (M : Market n m k) (hM : M.Standing) (hA2 : M.Assumption2)
    (hA3 : M.Assumption3) :
    ∃ (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ), M.IsParetoOptimal x y ∧ (x, y) ≠ (0, 0) := by
  obtain ⟨p, x, y, hCE⟩ := LaborFisherCE.theorem_9 M hM hA2 hA3
  exact ⟨x, y, LaborFisherCE.theorem_6 M hM hA2 p x y hCE⟩
