-- Prove2me | solution 1 for Noba2021.Bridges.levyFirstPositiveClockMarkMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:28:52.686999+00:00
-- url     : https://prove2.me/submissions/d014b5bd-774a-4c8d-9155-cec09dfcaf7e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (J : ℝ≥0 → Ω → ℝ) (hJ : IsLevyProcess J P) (hM : ∀ t, Measurable (J t)) :
    let τ (ω : Ω) := firstAbove J 0 ω
    AEMeasurable (fun ω => (τ ω:ℝ≥0∞)) P ∧
    AEMeasurable (fun ω => J ((τ ω).untopD 0) ω) P := by
  dsimp only
  let R (ω : Ω) := ∀ t, ContinuousWithinAt (fun s => J s ω) (Ici t) t
  have hR : ∀ᵐ ω ∂P, R ω := hJ.cadlag_ae.mono (fun ω ho t => (ho t).1)
  obtain ⟨S,hS,hSm,hSn⟩ := exists_measurable_superset_of_null (ae_iff.mp hR)
  let Y (t : ℝ≥0) (ω : Ω) := Sᶜ.indicator (J t) ω
  have hYm (t : ℝ≥0) : Measurable (Y t) := (hM t).indicator hSm.compl
  have hYr (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s ω) (Ici t) t := by
    by_cases h : ω∈S
    · simpa [Y,h] using (continuousWithinAt_const (b:=(0:ℝ)) :
          ContinuousWithinAt (fun _ : ℝ≥0 => (0:ℝ)) (Ici t) t)
    · have hp : R ω := by by_contra hn; exact h (hS hn)
      simpa [Y,h] using hp t
  let τ' (ω : Ω) : ℝ≥0∞ := (firstAbove Y 0 ω:ℝ≥0∞)
  have hτ' : Measurable τ' := Noba2021.Bridges.strictPositivePassageMeasurable Y 0 hYm hYr
  have hGood : ∀ᵐ ω ∂P, ω∉S := by
    rw [ae_iff]
    have he : {ω | ¬ω ∉ S}=S := by ext ω; simp
    rw [he]; exact hSn
  have hSeq : ∀ᵐ ω ∂P, ∀ t, Y t ω=J t ω := hGood.mono (fun ω h t => by simp [Y,h])
  have hτ : τ'=ᵐ[P] (fun ω => (firstAbove J 0 ω:ℝ≥0∞)) := by
    filter_upwards [hSeq] with ω ho
    change (firstAbove Y 0 ω:ℝ≥0∞)=(firstAbove J 0 ω:ℝ≥0∞)
    unfold firstAbove
    simp_rw [ho]
  refine ⟨hτ'.aemeasurable.congr hτ,?_⟩
  obtain ⟨V,hVm,hV⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have hP : Measurable (fun ω => fun t => Y t ω) := measurable_pi_lambda _ hYm
  have hPair : Measurable (fun ω => (fun t => Y t ω,(τ' ω).untopD (0:ℝ≥0))) :=
    hP.prodMk ((WithTop.measurable_untopD _).comp hτ')
  have H : AEMeasurable (fun ω => V ((fun t => Y t ω),(τ' ω).untopD 0)) P :=
    (hVm.comp hPair).aemeasurable
  apply H.congr
  filter_upwards [hSeq,hτ] with ω ho ht
  change V ((fun t => Y t ω),(τ' ω).untopD 0)=J ((firstAbove J 0 ω).untopD 0) ω
  rw [hV _ (hYr ω),ht,ho]
