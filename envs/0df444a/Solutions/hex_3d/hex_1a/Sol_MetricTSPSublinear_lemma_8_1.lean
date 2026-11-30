-- Prove2me | solution 1 for MetricTSPSublinear.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:51.955109+00:00
-- url     : https://prove2.me/submissions/d4268173-4530-4504-b399-1de6eb56ff14

import Definitions.hex_ff.hex_dc.Def_MTSPR_S8Y

open scoped Classical

theorem solution {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (Fr : MTSPS8.Frags I Co) (pr : MTSPS8.Par) {δ βbuf κ : ℝ} (hok : MTSPS8.ParOK Co pr δ)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → MTSPS8.CellDec Co)
    (hPD : MTSPS8.PortDensity Co dec pr.ℓ δ βbuf κ)
    (KP : ∀ ω, (dec ω).Idx → ℝ)
    (hKP : ∀ ω P, ¬ (dec ω).Contracted pr P → (dec ω).IsKPBound P (KP ω P))
    (t : ∀ ω, (dec ω).FIdx Fr pr → Fin n → ℝ)
    (ht : ∀ ω j, MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r (t ω j))
    (hopt : ∀ ω j t', MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase I.T.root, t' x ≤ ∑ x ∈ Finset.univ.erase I.T.root, t ω j x) :
    Cm.wTot - 8 * (I.M - Cm.wTot) - pr.Q * MTSPS8.cDam Co.r pr.ℓ δ Co.μ * Cm.wB - 2 * I.M / pr.Q -
        I.M / pr.lam - 9 * n * pr.σ -
        MTSPS8.errBudget n I.M (MetricTSPSublinear.cutLP I.d Co.S) Co.r pr.ℓ pr.lam pr.na δ βbuf κ ≤
      MTSPS8.avg (fun ω => (dec ω).Lobj Fr pr (KP ω) (t ω)) := by
  exact MTSPS8.lemma_8_1_final Cm Fr pr hok dec hPD KP hKP t ht hopt
