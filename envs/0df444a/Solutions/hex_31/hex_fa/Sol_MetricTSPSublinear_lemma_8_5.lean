-- Prove2me | solution 1 for MetricTSPSublinear.lemma_8_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:37:54.976567+00:00
-- url     : https://prove2.me/submissions/010f4b7b-3ef7-43c7-bf2a-6f38bb9fd1a6

import Definitions.hex_e2.hex_03.Def_MTSPR_S8X

open scoped Classical

theorem solution {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (pr : MTSPS8.Par) {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → MTSPS8.CellDec Co)
    {δ βbuf κ : ℝ} (hPD : MTSPS8.PortDensity Co dec pr.ℓ δ βbuf κ) (hok : MTSPS8.ParOK Co pr δ)
    (KP : ∀ ω, (dec ω).Idx → ℝ)
    (hKP : ∀ ω P, ¬ (dec ω).Contracted pr P → (dec ω).IsKPBound P (KP ω P)) :
    (∀ ω P, (dec ω).Damaged pr Cm P → (dec ω).wP P ≤ KP ω P) ∧
    MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
        ((dec ω).wP P + (dec ω).RP Cm P - (dec ω).GPreg pr Cm P)) -
      pr.Q * MTSPS8.cDam Co.r pr.ℓ δ Co.μ * Cm.wB ≤
    MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P), KP ω P) := by
  have hw : ∀ ω P, (dec ω).Damaged pr Cm P → (dec ω).wP P ≤ KP ω P := by
    intro ω P hd
    have hc : ¬ (dec ω).Contracted pr P := hd.1
    exact MTSPS8.KP_ge_wP (dec ω) P (fun hb => hc (Or.inl hb)) (KP ω P) (hKP ω P hc)
  refine ⟨hw, ?_⟩
  have h87 := MTSPS8.claim_8_7_pf Cm pr (fun Δ P h => MTSPS8.claim_8_6_pf Cm pr Δ P h) dec hPD hok
  have hdet : ∀ ω, ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
        ((dec ω).wP P + (dec ω).RP Cm P - (dec ω).GPreg pr Cm P) -
      ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
        ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P) ≤
      ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P), KP ω P := by
    intro ω
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have := hw ω P (Finset.mem_filter.mp hP).2
    linarith
  have ha := MTSPS8.avg_mono hdet
  rw [MTSPS8.avg_sub] at ha
  linarith
