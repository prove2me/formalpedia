-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_2_i_repaired
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T21:50:03.311059+00:00
-- url     : https://prove2.me/submissions/549c1b85-a1f0-48a5-9dc0-08318b588e62
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_5e.hex_0a.Thm_Kyprianou_Ch10_Draft_mechanism_psi_pos_of_exists_pos
import Theorems.hex_21.hex_02.Thm_Kyprianou_Ch10_Draft_exercise_10_2_i_resolvent_core
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
  Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
  T.killing = 0 →
  (∃ slope : EReal,
    HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
  (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →


    (∀ (x q : Time), 0 < x → 0 < q →    ∀ (C : Conditioning.CandidateLaw Ω) (kill : Ω → Mass)
      (f : Time → Time),
      Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
      Killing.HasExponentialKilling (X.law (x : ℝ)) kill q →
      IndependentKilling X kill →
      Continuous f → HasCompactSupport f →
        (∫⁻ t in Set.Ici (0 : ℝ),
          ENNReal.ofReal (Real.exp (-((q : ℝ) * t))) *
          (∫⁻ ω, (f (Real.toNNReal (X.path (Real.toNNReal t) ω)) : Mass) ∂ C.tilted) ∂
            (volume : Measure ℝ)) =
        ENNReal.ofReal
          ((Progeny.rightInverse (Mechanism.psi T) q).toReal /
            ((q : ℝ) * (x : ℝ))) *
        (∫⁻ y in Set.Ioc (0 : ℝ) (x : ℝ),
          ENNReal.ofReal
            (Real.exp (-((Progeny.rightInverse (Mechanism.psi T) q).toReal * y))) *
          (∫⁻ z : Mass,
            (f (Real.toNNReal ((x : ℝ) + z.toReal - y)) : Mass) *
            ENNReal.ofReal ((x : ℝ) + z.toReal - y) ∂
            (X.law (x : ℝ)).map (Kyprianou.Ch10.StageDExercises.runningSup X x kill)) ∂
              (volume : Measure ℝ)))
  := by
  intro Ω m X T hLaw hExp hkill hslope hnondeg
  obtain ⟨hpos, _⟩ :=
    Kyprianou.Ch10.Draft.mechanism_psi_pos_of_exists_pos T hkill hslope hnondeg
  exact Kyprianou.Ch10.Draft.exercise_10_2_i_resolvent_core Ω m X T
    hLaw hExp hkill hslope hpos
