-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:19:27.84304+00:00
-- url     : https://prove2.me/submissions/335e2f88-86c0-4956-8fef-f2224019f923

import Definitions.hex_e2.hex_03.Def_MTSPR_S8X

open scoped Classical

open MTSPS8 in
theorem solution {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (pr : MTSPS8.Par) {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → MTSPS8.CellDec Co)
    {δ βbuf κ : ℝ} (hPD : MTSPS8.PortDensity Co dec pr.ℓ δ βbuf κ) (hok : MTSPS8.ParOK Co pr δ) :
    MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
        ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P)) ≤
      pr.Q * MTSPS8.cDam Co.r pr.ℓ δ Co.μ * Cm.wB := by
  exact MTSPS8.claim_8_7_pf Cm pr (fun Δ P h => MTSPS8.claim_8_6_pf Cm pr Δ P h) dec hPD hok
