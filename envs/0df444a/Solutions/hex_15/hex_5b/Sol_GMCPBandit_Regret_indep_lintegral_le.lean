-- Prove2me | solution 1 for GMCPBandit.Regret.indep_lintegral_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:31:55.19049+00:00
-- url     : https://prove2.me/submissions/a6cc038c-07b5-42d1-9b0c-7159db76e886

import Mathlib

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → α) (Xv : Ω → β)
    (hH : Measurable H) (hX : Measurable Xv) (hind : IndepFun H Xv P)
    (F : α → β → ENNReal) (hF : Measurable (Function.uncurry F)) (B : α → ENNReal)
    (hBm : Measurable B) (hB : ∀ h, ∫⁻ x, F h x ∂(P.map Xv) ≤ B h) :
    ∫⁻ ω, F (H ω) (Xv ω) ∂P ≤ ∫⁻ ω, B (H ω) ∂P := by
  haveI : IsProbabilityMeasure (P.map H) := Measure.isProbabilityMeasure_map hH.aemeasurable
  haveI : IsProbabilityMeasure (P.map Xv) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have hmap : P.map (fun ω => (H ω, Xv ω)) = (P.map H).prod (P.map Xv) :=
    (indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable hX.aemeasurable).mp hind
  calc ∫⁻ ω, F (H ω) (Xv ω) ∂P
      = ∫⁻ p, Function.uncurry F p ∂(P.map (fun ω => (H ω, Xv ω))) := by
        rw [lintegral_map hF (hH.prodMk hX)]; rfl
    _ = ∫⁻ h, ∫⁻ x, F h x ∂(P.map Xv) ∂(P.map H) := by
        rw [hmap, lintegral_prod _ hF.aemeasurable]; rfl
    _ ≤ ∫⁻ h, B h ∂(P.map H) := lintegral_mono fun h => hB h
    _ = ∫⁻ ω, B (H ω) ∂P := lintegral_map hBm hH

