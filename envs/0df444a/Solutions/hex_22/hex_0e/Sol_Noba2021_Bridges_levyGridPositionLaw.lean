-- Prove2me | solution 1 for Noba2021.Bridges.levyGridPositionLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:38:55.334376+00:00
-- url     : https://prove2.me/submissions/be7b38a8-f665-474e-bdd8-8398802e954f

import Theorems.hex_c4.hex_09.Thm_Noba2021_Bridges_levyGridIncrementLaw
import Theorems.hex_71.hex_19.Thm_Noba2021_Bridges_gridRecoverFromIncrements
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hLaw : ∀ t, P.map (X t) = Q.map (Y t))
    (n : ℕ) (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) (h0 : u 0=0) :
    P.map (fun ω i => X (u i) ω) = Q.map (fun ω i => Y (u i) ω) := by
  obtain ⟨G,hG,hRec⟩ := Noba2021.Bridges.gridRecoverFromIncrements n
  let A (ω : Ω) (i : Fin n) := X (u i.succ) ω-X (u i.castSucc) ω
  let B (ω : Ω') (i : Fin n) := Y (u i.succ) ω-Y (u i.castSucc) ω
  have hA : Measurable A := measurable_pi_lambda _ (fun i => (hXm _).sub (hXm _))
  have hB : Measurable B := measurable_pi_lambda _ (fun i => (hYm _).sub (hYm _))
  have hAB : P.map A=Q.map B := Noba2021.Bridges.levyGridIncrementLaw P Q X Y
    hX hY hXm hYm hLaw n u hu
  have hax : G∘A = (fun ω i => X (u i) ω) := funext (fun ω => hRec (fun i => X (u i) ω)
    (by rw [h0,hX.start_zero]))
  have hby : G∘B = (fun ω i => Y (u i) ω) := funext (fun ω => hRec (fun i => Y (u i) ω)
    (by rw [h0,hY.start_zero]))
  rw [← hax,← hby,← Measure.map_map hG hA,← Measure.map_map hG hB,hAB]
