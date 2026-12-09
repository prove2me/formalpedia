-- Prove2me | solution 1 for Noba2021.Bridges.stoppedFutureDiscountFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:38:16.673425+00:00
-- url     : https://prove2.me/submissions/48cf4754-84a7-4914-9940-84f96b0cfc9e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (H : Ω → ℝ) (hH : Measurable[hτ.measurableSpace] H)
    (G : (ℝ≥0 → ℝ) → ℝ) (hG : Measurable G) :
    let S := {ω | τ ω ≠ ⊤};
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0;
    (∫ ω in S, H ω * G (fun u => M.X (s ω+u) ω-M.X (s ω) ω) ∂P) =
      (∫ ω in S, H ω ∂P) * ∫ ω, G (fun u => M.X u ω) ∂P := by
  dsimp only
  let S := {ω | τ ω ≠ ⊤}
  let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
  let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
  let m := P.restrict S
  let X (ω : Ω) (t : ℝ≥0) := M.X t ω
  let J (ω : Ω) := (H ω,V ω)
  let W (p : ℝ × (ℝ≥0 → ℝ)) := p.1*G p.2
  obtain ⟨hV,hLaw⟩ := Noba2021.Bridges.stoppedObservableFutureJoint M τ hτ H hH
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hHm : Measurable H := hH.mono hτ.measurableSpace_le le_rfl
  have hJ : AEMeasurable J m := hHm.aemeasurable.prodMk hV.restrict
  have hW : Measurable W := measurable_fst.mul (hG.comp measurable_snd)
  calc
    _ = ∫ p, W p ∂(m.map J) := (integral_map hJ hW.aestronglyMeasurable).symm
    _ = ∫ p, W p ∂((m.map H).prod (P.map X)) := by rw [hLaw]
    _ = (∫ x, x ∂(m.map H)) * (∫ p, G p ∂(P.map X)) :=
      integral_prod_mul id G
    _ = _ := by
      have hh : (∫ x : ℝ, x ∂(m.map H)) = ∫ ω, H ω ∂m :=
        integral_map (μ:=m) hHm.aemeasurable (show AEStronglyMeasurable (fun x : ℝ => x) (m.map H)
          from measurable_id.aestronglyMeasurable)
      have hg : (∫ p, G p ∂(P.map X)) = ∫ ω, G (X ω) ∂P :=
        integral_map hmX.aemeasurable hG.aestronglyMeasurable
      rw [hh,hg]
