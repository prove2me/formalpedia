-- Prove2me | solution 1 for LangtonsAnt.good_of_cert
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:55.135252+00:00
-- url     : https://prove2.me/submissions/9cab7adb-22c2-4127-b7ad-f38b6ebe9e19

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

open LangtonsAnt in
theorem solution {ζ : List Cell} {σ : State} {t : Nat} (hc : σ = run t (ofCells ζ))
    (h : ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) σ)) : Good ζ := by
  obtain ⟨w, D, R, hcert⟩ := h
  rw [hc, ← run_add] at hcert
  refine ⟨w, t + P * D, fun j => ?_⟩
  have key := hcert.highway P_pos j
  rw [← run_add, ← run_add] at key
  have e : t + P * D + (j + P) = t + P * D + j + P := by omega
  rw [e] at key
  exact key
