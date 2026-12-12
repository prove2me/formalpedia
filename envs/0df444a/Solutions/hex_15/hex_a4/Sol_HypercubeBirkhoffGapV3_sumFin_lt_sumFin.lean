-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.sumFin_lt_sumFin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:30:51.953817+00:00
-- url     : https://prove2.me/submissions/626e340d-3a3d-4edd-88a8-11686d4f4e68

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_0c.hex_8d.Thm_HypercubeBirkhoffGapV3_sumFin_le_sumFin

open HypercubeBirkhoffGapV3

theorem solution (f g : Nat → Int) (m j0 : Nat) (hj0 : j0 < m)
    (hle : ∀ i, i < m → f i ≤ g i) (hlt : f j0 < g j0) :
    sumFin f m < sumFin g m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumFin]
    by_cases hjm : j0 = m
    · subst hjm
      have h1 := sumFin_le_sumFin f g j0 (fun i hi => hle i (by omega))
      omega
    · have h1 := ih (by omega) (fun i hi => hle i (by omega))
      have h2 := hle m (by omega)
      omega
