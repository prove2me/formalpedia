-- Prove2me | solution 1 for semiprimeCounting_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T22:40:50.380346+00:00
-- url     : https://prove2.me/submissions/a96630d5-2353-43e6-98b0-50490a71041b

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_d6.hex_94.Thm_semiprimeCounting_half_primeCounting

theorem solution :
    Filter.Tendsto semiprimeCounting Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n => semiprimeCounting_half_primeCounting n) ?_
  rw [Filter.tendsto_atTop]
  intro b
  have h := Filter.tendsto_atTop.mp Nat.tendsto_primeCounting b
  rw [Filter.eventually_atTop] at h
  obtain ⟨a, ha⟩ := h
  rw [Filter.eventually_atTop]
  exact ⟨2 * a, fun n hn => ha _ (by omega)⟩
