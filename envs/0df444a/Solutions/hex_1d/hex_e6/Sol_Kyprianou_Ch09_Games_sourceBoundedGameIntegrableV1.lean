-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceBoundedGameIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:51:27.688484+00:00
-- url     : https://prove2.me/submissions/223cdd54-4e96-4320-90ec-a212f3002761

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_ef.hex_74.Thm_Kyprianou_Ch09_McKean_stoppedBoundedPayoffIntegrable

open MeasureTheory Set Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Bounded nonnegative game gains are genuinely integrable at any
admissible stopping pair; the tie convention includes a constant terminal. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : SourceModel P X F)
    (G H : ℝ → ℝ) (q x K terminalG terminalH : ℝ) (hq : 0 ≤ q)
    (hG : Measurable G) (hH : Measurable H)
    (hbG : ∀ y, 0 ≤ G y ∧ G y ≤ K) (hbH : ∀ y, 0 ≤ H y ∧ H y ≤ K)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) (hσ : AdmissibleStop F σ) :
    Integrable (gameGain X G H q x (fun _ => terminalG) (fun _ => terminalH) τ σ) P := by
  classical
  have hS (J : ℝ → ℝ) (hJ : Measurable J) (hbJ : ∀ y, 0 ≤ J y ∧ J y ≤ K)
      (T : Ω → WithTop ℝ≥0) (hT : AdmissibleStop F T) (c : ℝ) :
      Integrable (stoppedGain X J q x (fun _ => c) T) P := by
    obtain ⟨hTm,hU,_,_⟩ := Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw P F X hX T hT
    have h0 := Kyprianou.Ch09.McKean.stoppedBoundedPayoffIntegrable
      P X J q x K hq hJ hbJ T hTm (measurable_snd.comp hU)
    let A := {w : Ω | T w = ⊤}
    have hm : MeasurableSet A := (measurableSet_singleton _).preimage hTm
    have he : stoppedGain X J q x (fun _ => c) T =
        A.piecewise (fun _ => c) (stoppedGain X J q x (fun _ => 0) T) := by
      funext w
      cases h : T w using WithTop.recTopCoe with
      | top => simp [A,Set.piecewise,stoppedGain,h]
      | coe t =>
        have hn : w ∉ A := by
          intro hw
          change T w = ⊤ at hw
          exact WithTop.coe_ne_top (h.symm.trans hw)
        rw [Set.piecewise_eq_of_notMem _ _ _ hn]
        simp [stoppedGain,h]
    rw [he]
    exact Integrable.piecewise hm (integrable_const c).integrableOn h0.integrableOn
  have hA : MeasurableSet {w | τ w ≤ σ w} :=
    measurableSet_le (show IsStoppingTime F τ from hτ).measurable'
      (show IsStoppingTime F σ from hσ).measurable'
  let B := {w | τ w ≤ σ w}
  have hEq : gameGain X G H q x (fun _ => terminalG) (fun _ => terminalH) τ σ =
      B.piecewise (stoppedGain X G q x (fun _ => terminalG) τ)
        (stoppedGain X H q x (fun _ => terminalH) σ) := by
    funext w
    by_cases h : τ w ≤ σ w <;> simp [gameGain,Set.piecewise,B,h]
  rw [hEq]
  exact Integrable.piecewise hA (hS G hG hbG τ hτ terminalG).integrableOn
    (hS H hH hbH σ hσ terminalH).integrableOn
