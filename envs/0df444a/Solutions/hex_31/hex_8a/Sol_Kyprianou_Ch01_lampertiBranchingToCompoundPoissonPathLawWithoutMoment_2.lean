-- Prove2me | solution 2 for Kyprianou.Ch01.lampertiBranchingToCompoundPoissonPathLawWithoutMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-22T15:21:42.746794+00:00
-- url     : https://prove2.me/submissions/5716bfa6-f2e3-4d53-afe7-7c2bceb5f07f

import Mathlib
import Definitions.hex_15.hex_e7.Def_Kyprianou_Ch01_ForwardLampertiPaths
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Theorems.hex_45.hex_b1.Thm_Kyprianou_Ch01_lampertiForwardFiniteDimensionalLawWithoutMoment
import Theorems.hex_d3.hex_46.Thm_Kyprianou_Ch01_lampertiForwardPathMapsAEMeasurableWithoutMoment
import Theorems.hex_a9.hex_7e.Thm_Kyprianou_Ch01_pathMeasureEqOfAEFiniteDimensionalLaws

open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The original no-moment Lamperti path-law theorem follows from equality
of all finite-dimensional laws and almost-everywhere measurability of both
transformed paths. -/
theorem solution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (Y : ℝ≥0 → Ω → ℕ)
    (P : ℕ → Measure Ω) (law : PopulationLaws)
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (rate : ℝ≥0) (hRate : 0 < rate)
    (offspring : PMF ℕ) (hNoNullJumps : offspring 1 = 0)
    (hBranching : HasBranchingProperty law)
    (hMarkov : IsPopulationMarkovPath Y P law)
    (hSemigroup : IsPopulationMarkovSemigroup law)
    (hGenerator : IsBranchingRateGenerator law rate offspring)
    (hInitial : ∀ y : ℕ, P y {ω | Y 0 ω = y} = 1)
    (hMeas : ∀ t : ℝ≥0, Measurable (Y t))
    (hCadlag : ∀ y : ℕ, ∀ᵐ ω ∂P y,
      IsCadlag (fun t : ℝ≥0 => Y t ω))
    (arrival marks : ℕ → Ω' → ℝ)
    (jumpLaw : Measure ℝ) [IsProbabilityMeasure jumpLaw]
    (hDriver : IsCompoundPoissonDriver
      arrival marks rate jumpLaw Q)
    (hSupport : jumpLaw
      {x : ℝ | ∃ k : ℕ, x = (k : ℝ) - 1} = 1)
    (hJumpMass : ∀ k : ℕ,
      jumpLaw ({((k : ℝ) - 1)} : Set ℝ) = offspring k) :
    ∀ y : ℕ,
      (P y).map
        (fun ω => fun t : ℝ≥0 => (branchingToPoisson Y t ω : ℤ)) =
      Q.map
        (fun ω => fun t : ℝ≥0 =>
          stoppedIntegerCompoundPoisson y arrival marks t ω) := by
  intro y
  let F : Ω → (ℝ≥0 → ℤ) :=
    fun ω t => (branchingToPoisson Y t ω : ℤ)
  let G : Ω' → (ℝ≥0 → ℤ) :=
    fun ω t => stoppedIntegerCompoundPoisson y arrival marks t ω
  letI : IsProbabilityMeasure (P y) := hMarkov.1 y
  have hMaps :=
    Kyprianou.Ch01.lampertiForwardPathMapsAEMeasurableWithoutMoment
      Y P law Q rate hRate offspring hNoNullJumps
      hBranching hMarkov hSemigroup hGenerator hInitial
      hMeas hCadlag arrival marks jumpLaw hDriver hSupport hJumpMass y
  have hJoint : ∀ n : ℕ, ∀ times : Fin n → ℝ≥0,
      (P y).map (fun ω => fun i : Fin n => F ω (times i)) =
      Q.map (fun ω => fun i : Fin n => G ω (times i)) := by
    intro n times
    simpa [F, G] using
      Kyprianou.Ch01.lampertiForwardFiniteDimensionalLawWithoutMoment
        Y P law Q rate hRate offspring hNoNullJumps
        hBranching hMarkov hSemigroup hGenerator hInitial
        hMeas hCadlag arrival marks jumpLaw hDriver hSupport hJumpMass y n times
  simpa [F, G] using
    Kyprianou.Ch01.pathMeasureEqOfAEFiniteDimensionalLaws
      (P y) Q F G hMaps.1 hMaps.2 hJoint
