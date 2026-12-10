-- Prove2me | solution 1 for Cycbp.bip_to_cl_compose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:55:04.085745+00:00
-- url     : https://prove2.me/submissions/de8e9080-a1bb-4a9e-8994-b93c302ad1c6

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_17.hex_1e.Thm_Cycbp_stepP_hub
import Theorems.hex_f9.hex_4a.Thm_Cycbp_stepK_cl

open Cycbp SimpleGraph

theorem solution {k j i : ℕ} (hk5 : 5 ≤ k) (hi : 1 ≤ i) (h2 : 2 * i + 2 = j)
    (hjh : 2 * j + 1 ≤ k) (hY : 2 * j + 3 ≤ k) (H : HoldsBip k j i (by omega)) :
    HoldsCl k j (i + 2) (by omega) := by
  have hub := Cycbp.stepP_hub (k := k) hk5 (j := j) (i := i) hi h2 hjh H
  exact Cycbp.stepK_cl (k := k) (j := j) (g := i + 1) hk5 (by omega) (by omega) hjh hub hY
