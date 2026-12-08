-- Prove2me | solution 1 for Kyprianou.Ch10.Round27.repair_10_12_tilted_family
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T18:31:41.50461+00:00
-- url     : https://prove2.me/submissions/586df579-a1a4-4956-aa5f-01ad071118b1

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Theorems.hex_94.hex_01.Thm_Kyprianou_Ch10_result_10_12_v3

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ (C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω)
          (F : Filtration Time m),
          Kyprianou.Ch10.Round21.IsPopulationConditioningFamily Y ρ x C ∧
          (∀ (t : Time) (A : Set Ω),
            @MeasurableSet Ω (naturalPast Y t) A →
            C.tilted t A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) ∧
          (∀ t : Time, C.tilted t Set.univ = 1) ∧
          (∀ (t : Time) (A : Set Ω),
            @MeasurableSet Ω (naturalPast Y t) A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {ω | (t : Mass) + (s : Mass) < extinction Y ω}) atTop
              (nhds (C.tilted t A))) ∧
          (∀ t : Time, C.tilted t {ω | Y.process t ω = 0} = 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧
          OriginalLawMartingaleClause Y F ρ x := by
  exact Kyprianou.Ch10.result_10_12_v3
