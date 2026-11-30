-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45PathLawCutoffTransferV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:07:24.059806+00:00
-- url     : https://prove2.me/submissions/51906350-9f7b-41aa-8e89-6aa18d811a22

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_fb.hex_4f.Thm_Kyprianou_Ch02_levyWholePathLawEqOfCharFunV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Transfer convergence of measurable path functionals through equal Lévy path laws. -/
theorem solution {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (Y : NNReal → Λ → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hchar : ∀ t : NNReal, ∀ ξ : ℝ, charFun (P.map (X t)) ξ = charFun (Q.map (Y t)) ξ)
    (T : NNReal) (G : ℕ → (NNReal → ℝ) → ℝ) (hG : ∀ n, Measurable (G n))
    (hlim : ∀ᵐ w ∂Q, Tendsto (fun n => G n (fun t => Y t w)) atTop (nhds (Y T w))) :
    ∀ᵐ w ∂P, Tendsto (fun n => G n (fun t => X t w)) atTop (nhds (X T w)) := by
  let A : Ω → (NNReal → ℝ) := fun w t => X t w
  let B : Λ → (NNReal → ℝ) := fun w t => Y t w
  have hA := Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 P X hX
  have hB := Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q Y hY
  have hpath := Kyprianou.Ch02.levyWholePathLawEqOfCharFunV1 P Q X Y hX hY hchar
  let E : Set (NNReal → ℝ) := {f | Tendsto (fun n => G n f) atTop (nhds (f T))}
  have hE : MeasurableSet E := by
    have hm := measurableSet_tendsto (l := atTop) (nhds (0 : ℝ))
      (fun n => (hG n).sub (measurable_pi_apply T))
    convert hm using 1
    ext f
    constructor
    · intro h
      simpa [sub_self] using h.sub (tendsto_const_nhds (x := f T))
    · intro h
      change Tendsto (fun n => G n f - f T) atTop (nhds (0 : ℝ)) at h
      change Tendsto (fun n => G n f) atTop (nhds (f T))
      have hh := h.add (tendsto_const_nhds (x := f T))
      simpa only [sub_add_cancel,zero_add] using hh
  have hz : Q (B ⁻¹' Eᶜ) = 0 := by
    exact ae_iff.mp hlim
  have hz' : P (A ⁻¹' Eᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hA hE.compl, hpath,
      Measure.map_apply_of_aemeasurable hB hE.compl, hz]
  exact ae_iff.mpr hz'
