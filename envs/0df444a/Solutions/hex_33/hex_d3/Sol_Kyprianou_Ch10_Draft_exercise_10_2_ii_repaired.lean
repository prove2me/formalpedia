-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T21:31:56.291913+00:00
-- url     : https://prove2.me/submissions/9ceda7fa-e7d5-42bd-85ae-70d2d2a782d5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas
import Theorems.hex_24.hex_be.Thm_Kyprianou_Ch10_Draft_exercise_10_2_ii_repaired_trichotomy
import Theorems.hex_01.hex_3e.Thm_Kyprianou_Ch10_Draft_exercise_10_2_ii_repaired_potential_identity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)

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
      (∀ x : Time, 0 < x →
      ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
        IsLevyConditioning X x C →
        IsZeroScaleFunction T W →
        ∀ B : Set ℝ, MeasurableSet B →
          (∫⁻ t in Set.Ici (0 : ℝ),
            C.tilted {ω | X.path (Real.toNNReal t) ω ∈ B} ∂
              (volume : Measure ℝ)) =
          (∫⁻ y in B ∩ Set.Ici (0 : ℝ),
            ENNReal.ofReal ((y / (x : ℝ)) *
              (W (Real.toNNReal y) -
                (if y < (x : ℝ) then 0 else W (Real.toNNReal (y - (x : ℝ)))))) ∂
              (volume : Measure ℝ))) := by
  intro Ω m
  letI mΩ : MeasurableSpace Ω := m
  intro X T hLaw hExp hkill hslope hnondeg x hx C W hCond hW B hB
  exact Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_potential_identity
    Ω m X T hLaw hExp hkill hslope
    (Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_trichotomy
      T hkill hslope hnondeg)
    x hx C W hCond hW B hB
