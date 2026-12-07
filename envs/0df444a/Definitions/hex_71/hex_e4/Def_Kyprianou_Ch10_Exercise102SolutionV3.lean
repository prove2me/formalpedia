-- Prove2me | Definitions.hex_71.hex_e4.Def_Kyprianou_Ch10_Exercise102SolutionV3
-- name    : Kyprianou_Ch10_Exercise102SolutionV3
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-07T01:08:14.726791+00:00
-- url     : https://prove2.me/theorems/71e4faa2-1fab-56b3-b7ec-44fb706319ff
-- title:
--   Exercise 10.2: Lévy conditioning, occupation, and the corrected two-sided exit
-- statement:
--   Keep the three source parts. Require a measurable exponential clock and the continuous positive zero-scale representative. In the critical exit formula use the numerator W(z−x) from solution equation (S.22), and retain convergence of the conditioned path to infinity.
-- source:
--   Kyprianou (2006), Exercise 10.2, p. 292 and solution equation (S.22), p. 357.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises
  (IsLevyConditioning IsZeroScaleFunction runningSup firstAbove firstBelow)

namespace Kyprianou.Ch10.Exercise102SolutionV3

/-- Chapter 8 uses the continuous representative, positive at every positive level. -/
def SourceZeroScaleFunction (T : Mechanism.Parameters) (W : Time → ℝ) : Prop :=
  IsZeroScaleFunction T W ∧ Continuous W ∧ ∀ a : Time, 0 < a → 0 < W a

def exercise10_2_part_i_v2 {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) : Prop :=
  Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
  T.killing = 0 →
  (∃ slope : EReal,
    HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
  MechanismGrows T →


    (∀ (x q : Time), 0 < x → 0 < q →    ∀ (C : Conditioning.CandidateLaw Ω) (kill : Ω → Mass)
      (f : Time → Time),
      IsLevyConditioning X x C →
      Killing.HasExponentialKilling (X.law (x : ℝ)) kill q →
      IndependentKilling X kill →
      AEMeasurable kill (X.law (x : ℝ)) →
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
            (X.law (x : ℝ)).map (runningSup X x kill)) ∂
              (volume : Measure ℝ)))

def exercise10_2_part_ii_v2 {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) : Prop :=
  Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
  T.killing = 0 →
  (∃ slope : EReal,
    HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
  MechanismGrows T →


    (∀ x : Time, 0 < x →
    ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
      IsLevyConditioning X x C →
      SourceZeroScaleFunction T W →
      ∀ B : Set ℝ, MeasurableSet B →
        (∫⁻ t in Set.Ici (0 : ℝ),
          C.tilted {ω | X.path (Real.toNNReal t) ω ∈ B} ∂
            (volume : Measure ℝ)) =
        (∫⁻ y in B ∩ Set.Ici (0 : ℝ),
          ENNReal.ofReal ((y / (x : ℝ)) *
            (W (Real.toNNReal y) -
              (if y < (x : ℝ) then 0 else W (Real.toNNReal (y - (x : ℝ)))))) ∂
            (volume : Measure ℝ)))

def exercise10_2_part_iii_v3 {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) : Prop :=
  Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
  T.killing = 0 →
  (∃ slope : EReal,
    HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
  MechanismGrows T →


    (CriticalMechanism (Mechanism.psi T) →
    ∀ (x : Time), 0 < x →
      ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
        IsLevyConditioning X x C →
        SourceZeroScaleFunction T W →
        (∀ (y z : ℝ), 0 ≤ y → y < (x : ℝ) → (x : ℝ) < z →
          C.tilted {ω | firstAbove X z ω < firstBelow X y ω} =
            ENNReal.ofReal (1 -
              (y / (x : ℝ)) *
                (W (Real.toNNReal (z - (x : ℝ))) /
                  W (Real.toNNReal (z - y))))) ∧
        C.tilted {ω | Tendsto (fun t : Time => X.path t ω) atTop atTop} = 1)

def Exercise102IV2 : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      exercise10_2_part_i_v2 X T

def Exercise102IIV2 : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      exercise10_2_part_ii_v2 X T

def Exercise102IIIV3 : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      exercise10_2_part_iii_v3 X T

def Exercise102V3 : Prop :=
  Exercise102IV2 ∧ Exercise102IIV2 ∧ Exercise102IIIV3

end Kyprianou.Ch10.Exercise102SolutionV3


