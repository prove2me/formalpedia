-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:19:27.627207+00:00
-- url     : https://prove2.me/submissions/fccc383c-11e7-4c31-9bf5-8bad9c9d97ee

import Definitions.hex_e2.hex_03.Def_MTSPR_S8X

open scoped Classical

open MTSPS8 in
theorem solution {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (pr : MTSPS8.Par) (Δ : MTSPS8.CellDec Co) (P : Δ.Idx) (hP : ¬ Δ.Contracted pr P) :
    Δ.RP Cm P - Δ.GPreg pr Cm P ≤ Δ.mPc P := by
  exact MTSPS8.claim_8_6_pf Cm pr Δ P hP
