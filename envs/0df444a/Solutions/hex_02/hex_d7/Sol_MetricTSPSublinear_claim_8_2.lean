-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:19:27.626549+00:00
-- url     : https://prove2.me/submissions/d6449476-c738-4431-972c-308a631918fe

import Definitions.hex_e2.hex_03.Def_MTSPR_S8X

open scoped Classical

open MTSPS8 in
theorem solution {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → MTSPS8.CellDec Co)
    {ℓ δ βbuf κ : ℝ} (hPD : MTSPS8.PortDensity Co dec ℓ δ βbuf κ) (hℓ : 0 < ℓ) (hδ : 0 ≤ δ) :
    Cm.wTot - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f - Co.r * (3 * I.M / ℓ + n * δ) ≤
      MTSPS8.avg (fun ω => ∑ P, (dec ω).RP Cm P) := by
  have h1 : ∀ ω, Cm.wTot - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f -
      Co.r * (((I.nr.filter (dec ω).Crossing).card : ℝ)) ≤ ∑ P, (dec ω).RP Cm P :=
    fun ω => MTSPS8.claim_8_2_det_pf Cm (dec ω)
  have h2 := MTSPS8.avg_mono h1
  rw [MTSPS8.avg_sub, MTSPS8.avg_const, MTSPS8.avg_smul] at h2
  have h3 := MTSPS8.claim_8_2_prob_pf dec hPD hℓ hδ
  have hr := Co.hr.le
  nlinarith
