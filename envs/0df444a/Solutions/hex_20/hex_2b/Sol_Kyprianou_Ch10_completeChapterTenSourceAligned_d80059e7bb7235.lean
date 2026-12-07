-- Prove2me | solution 1 for Kyprianou.Ch10.completeChapterTenSourceAligned_d80059e7bb7235
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:25:00.646128+00:00
-- url     : https://prove2.me/submissions/012ac50c-fe73-4882-ab78-3105f999b56e

import Theorems.hex_6b.hex_15.Thm_Kyprianou_Ch10_Draft_result_10_1
import Theorems.hex_7a.hex_e1.Thm_Kyprianou_Ch10_LampertiRepair_theorem_10_2_measurable_killing_v2
import Theorems.hex_6d.hex_bb.Thm_Kyprianou_Ch10_Draft_result_10_3
import Theorems.hex_80.hex_2e.Thm_Kyprianou_Ch10_Draft_result_10_5
import Theorems.hex_1c.hex_d2.Thm_Kyprianou_Ch10_result_10_6_v2
import Theorems.hex_7b.hex_32.Thm_Kyprianou_Ch10_result_10_7_v3
import Theorems.hex_b9.hex_06.Thm_Kyprianou_Ch10_result_10_8_v2
import Theorems.hex_e9.hex_a3.Thm_Kyprianou_Ch10_result_10_9_v2
import Theorems.hex_34.hex_f6.Thm_Kyprianou_Ch10_result_10_10_v2
import Theorems.hex_5b.hex_aa.Thm_Kyprianou_Ch10_result_10_11_v2
import Theorems.hex_82.hex_b5.Thm_Kyprianou_Ch10_result_10_12_v2
import Theorems.hex_28.hex_78.Thm_Kyprianou_Ch10_LampertiRepair_canonical_lemma_10_13_with_immigration_triplet
import Theorems.hex_f1.hex_7b.Thm_Kyprianou_Ch10_LampertiRepair_lemma_10_14_conditioned_natural_histories_v2
import Theorems.hex_b2.hex_cf.Thm_Kyprianou_Ch10_Draft_exercise_10_1
import Theorems.hex_8a.hex_e5.Thm_Kyprianou_Ch10_Exercise102Repair_exercise102_solution_v3_final
import Theorems.hex_89.hex_af.Thm_Kyprianou_Ch10_Exercise103Repair_full_exercise_10_3
import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_71.hex_e4.Def_Kyprianou_Ch10_Exercise102SolutionV3
import Definitions.hex_02.hex_2f.Def_Kyprianou_Ch10_Exercise103RepairV2
set_option autoImplicit false
open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinctionProbability MechanismGrows GreyAtInfinity)
open MeasureTheory Set Filter
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows populationSup)
open MeasureTheory
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)
open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning levyDensity levyNaturalPast populationDensity)
open scoped ENNReal NNReal Topology

theorem solution :
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_1) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (T : Mechanism.Parameters),
      (Measurable kill → StageDPathwise.theorem10_2_forward_pathwise X kill T) ∧
        StageDPathwise.theorem10_2_reverse_extended T) ∧
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_3) ∧
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_5) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      ((∃ x : Time, 0 < x ∧ extinctionProbability Y x < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → extinctionProbability Y x < 1)) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
      (∀ (x a : Time), 0 < x → x ≤ a →
        ∀ W : Time → ℝ, Continuous W → IsScaleFunction T 0 W → 0 < W a →
        (Y.law x {ω | populationSup Y ω ≤ (a : Mass)}).toReal = W (a - x) / W a) ∧
      (∀ x : Time, 0 < x →
        Y.law x {ω | populationSup Y ω < ⊤} =
          Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
      ((∀ x : Time, 0 < x → Y.law x {ω | populationSup Y ω < ⊤} = 1) ↔
        ¬ SupercriticalMechanism (Mechanism.psi T))) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
      ∀ (x q : Time), 0 < x →
        (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
          Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass))) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.theorem10_10_source_typeV2 X T) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.lemma10_11_source_typeV2 X T) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ (ν : Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
          (F : Filtration Time m),
          IsProbabilityMeasure ν ∧ (∀ t : Time, Measurable (fun p => U p t)) ∧
          (∀ t : Time, ν.map (fun p => fun s : Iic t => U p s) =
            ((Y.law x).withDensity (populationDensity Y ρ x t)).map
              (fun w => fun s : Iic t => Y.process s.1 w)) ∧
          (∀ (t : Time) (A : Set Ω), MeasurableSet[naturalPast Y t] A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {w | (t : Mass)+(s : Mass) < extinction Y w}) atTop
              (nhds (((Y.law x).withDensity (populationDensity Y ρ x t)) A))) ∧
          (∀ᵐ p ∂ν, ∀ t : Time, U p t ≠ 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
        HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
        HasIdentifiedMechanism Y T → T.killing = 0 →
        HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
        ∃ (I : Immigration.Parameters) (B : Immigration.CBIRaw (Time → Mass))
          (u : ℝ → Time → ℝ),
          Mechanism.HasCumulantODE u T ∧ B.state = (fun t p => p t) ∧
          I.drift = T.gaussianVariance ∧ I.jumps = T.jumps.withDensity (fun z : Time => (z : Mass)) ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ → Immigration.phi I θ =
            ENNReal.ofReal (deriv (fun r => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ) - ρ)) ∧
          Immigration.HasCBILaplace B I (fun t θ => Real.toNNReal (u t θ)) ∧
          ∀ x t : Time, 0 < x →
            (B.original x).map (fun p => fun s : Iic t => p s) =
              ((Y.law x).withDensity (populationDensity Y ρ x t)).map
                (fun w => fun s : Iic t => Y.process s.1 w)) ∧
    (∀ (ΩX ΩY : Type) (mX : MeasurableSpace ΩX) (mY : MeasurableSpace ΩY),
      letI : MeasurableSpace ΩX := mX
      letI : MeasurableSpace ΩY := mY
      ∀ (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY)
        (T : Mechanism.Parameters) (XC : Time → Conditioning.CandidateLaw ΩX)
        (YC : Time → Conditioning.CandidateLaw ΩY),
      Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T →
  HasBranching Y → HasPathMarkov Y →
  HasCadlagPaths Y → HasIdentifiedMechanism Y T →
  CriticalMechanism (Mechanism.psi T) → T.killing = 0 →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
  (∀ x : Time, 0 < x →
    (XC x).original = X.law (x : ℝ) ∧
    (YC x).original = Y.law x ∧
    Conditioning.HasConditionedProbability (XC x) ∧
    Conditioning.HasConditionedProbability (YC x) ∧
    (∀ (t : Time) (A : Set ΩX), 0 < t →
      @MeasurableSet ΩX (Kyprianou.Ch10.StageDConditioning.levyNaturalPast X t) A →
      (XC x).tilted A =
        ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ)) ∧
    (∀ (t : Time) (A : Set ΩY), 0 < t →
      @MeasurableSet ΩY (naturalPast Y t) A →
      (YC x).tilted A =
        ∫⁻ ω in A, populationDensity Y 0 x t ω ∂ Y.law x)) →
  (∀ x : Time, 0 < x → ∀ᵐ w ∂(YC x).tilted, ∀ t : Time,
    ContinuousWithinAt (fun s => Y.process s w) (Ici t) t) →
  (∀ x : Time, 0 < x →
    (XC x).tilted.map
      (fun ω : ΩX => fun t : Time =>
        ENNReal.ofReal
          (X.path (Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)).toNNReal ω)) =
    (YC x).tilted.map (fun ω : ΩY => fun t : Time => Y.process t ω)) ∧
  (∀ x : Time, 0 < x →
    (YC x).tilted.map
      (fun ω : ΩY => fun t : Time =>
        encodeKilled (lampertiReverse Y ω t)) =
    (XC x).tilted.map
      (fun ω : ΩX => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path
          (Levy.firstStrictNegative X.path) t ω)))) ∧
    (Kyprianou.Ch10.StageD1Certificates.certExercise10_1) ∧
    (Kyprianou.Ch10.Exercise102SolutionV3.Exercise102V3) ∧
    (Kyprianou.Ch10.Exercise103Repair.FullExercise) := by
  exact ⟨Kyprianou.Ch10.Draft.result_10_1,
    Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2,
    Kyprianou.Ch10.Draft.result_10_3,
    Kyprianou.Ch10.Draft.result_10_5,
    Kyprianou.Ch10.result_10_6_v2,
    Kyprianou.Ch10.result_10_7_v3,
    Kyprianou.Ch10.result_10_8_v2,
    Kyprianou.Ch10.result_10_9_v2,
    Kyprianou.Ch10.result_10_10_v2,
    Kyprianou.Ch10.result_10_11_v2,
    Kyprianou.Ch10.result_10_12_v2,
    Kyprianou.Ch10.LampertiRepair.canonical_lemma_10_13_with_immigration_triplet,
    Kyprianou.Ch10.LampertiRepair.lemma_10_14_conditioned_natural_histories_v2,
    Kyprianou.Ch10.Draft.exercise_10_1,
    Kyprianou.Ch10.Exercise102Repair.exercise102_solution_v3_final,
    Kyprianou.Ch10.Exercise103Repair.full_exercise_10_3⟩
