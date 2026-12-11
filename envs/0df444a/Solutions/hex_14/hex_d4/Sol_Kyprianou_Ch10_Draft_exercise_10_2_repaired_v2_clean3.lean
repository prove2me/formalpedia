-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:59:53.912071+00:00
-- url     : https://prove2.me/submissions/2157776f-b690-464d-8df8-9f02e7790c60

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2_clean2
-- Original card          : Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2_clean
-- Original proof         : submission 55a1b87e-7538-4e50-9cd9-8ac17ae2d684 by pageman (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of pageman.
--

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_da.hex_53.Thm_Kyprianou_Ch10_Draft_exercise_10_2_i_resolvent_core_v2
import Theorems.hex_e6.hex_12.Thm_Kyprianou_Ch10_Draft_exercise_10_2_ii_repaired_potential_identity_v2_clean3
import Theorems.hex_64.hex_e9.Thm_Kyprianou_Ch10_Draft_exercise_10_2_iii_repaired_v2_clean3
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction firstAbove firstBelow)

/-- The second repair of the Exercise 10.2 obligation. The three parts are the three
    proved second-repair cards, each imported as a platform theorem; the parent
    auto-resolves when every imported child is proved. -/
theorem solution :
    (

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω),
      Levy.HasLevyLaw X →
      Measurable (fun p : Time × Ω => X.path p.1 p.2) →
      ∀ (x : Time) (q : ℝ), 0 < x → 0 < q →
      ∀ (C : Conditioning.CandidateLaw Ω) (f : ℝ → Mass),
        IsLevyConditioning X x C →
        Measurable f →
        let S : Set (Ω × ℝ) :=
          {p | (Real.toNNReal p.2 : Mass) < Levy.firstStrictNegative X.path p.1}
        let g : Ω × ℝ → Mass := fun p =>
          ENNReal.ofReal (X.path (Real.toNNReal p.2) p.1 / (x : ℝ)) *
            f (X.path (Real.toNNReal p.2) p.1)
        (∫⁻ p, S.indicator g p ∂ (X.law (x : ℝ)).prod (ProbabilityTheory.expMeasure q)) =
        ∫⁻ t in Set.Ici (0 : ℝ),
          (ENNReal.ofReal q * ENNReal.ofReal (Real.exp (-(q * t)))) *
            (∫⁻ w, f (X.path (Real.toNNReal t) w) ∂ C.tilted) ∂
              (volume : Measure ℝ)
  ) ∧ (

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ) →
      (∀ x : Time, 0 < x →
      ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
        IsLevyConditioning X x C →
        IsZeroScaleFunction T W →
        Continuous W →
        (∀ a : Time, 0 < a → 0 < W a) →
        ∀ B : Set ℝ, MeasurableSet B →
          (∫⁻ t in Set.Ici (0 : ℝ),
            C.tilted {ω | X.path (Real.toNNReal t) ω ∈ B} ∂
              (volume : Measure ℝ)) =
          (∫⁻ y in B ∩ Set.Ici (0 : ℝ),
            ENNReal.ofReal ((y / (x : ℝ)) *
              (W (Real.toNNReal y) -
                (if y < (x : ℝ) then 0 else W (Real.toNNReal (y - (x : ℝ)))))) ∂
              (volume : Measure ℝ)))
  ) ∧ (

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
      ∀ (x : Time) (y z : ℝ), 0 < x → y < (x : ℝ) → (x : ℝ) < z →
      ∀ (W : Time → ℝ),
        IsZeroScaleFunction T W →
        Continuous W →
        MeasurableSet {w | firstBelow X y w < firstAbove X z w} →
        X.law (x : ℝ) {w | firstBelow X y w < firstAbove X z w} =
          ENNReal.ofReal
            (W (Real.toNNReal (z - (x : ℝ))) / W (Real.toNNReal (z - y)))
  ) := by
  exact ⟨
    Kyprianou.Ch10.Draft.exercise_10_2_i_resolvent_core_v2,
    Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_potential_identity_v2_clean3,
    Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired_v2_clean3⟩
