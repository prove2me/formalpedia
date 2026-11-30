-- Prove2me | solution 1 for Kyprianou.Ch01.branchingOneAncestorLaplaceBelowOnePositiveRate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T08:00:25.667247+00:00
-- url     : https://prove2.me/submissions/2ef99e0a-304b-4e08-8cde-f3832077bfe9

import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Theorems.hex_69.hex_07.Thm_Kyprianou_Ch01_pmfLaplaceStrictBelowOneOfPositiveOneAtom
import Theorems.hex_a2.hex_bb.Thm_Kyprianou_Ch01_positiveOneAncestorDiagonalMassAtFiniteTime
open Kyprianou.Ch01 MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (rate : ℝ≥0) (hrate : 0 < rate) (offspring : PMF ℕ)
    (K : PopulationLaws)
    (hSemi : IsPopulationMarkovSemigroup K)
    (hInit : ∀ y : ℕ, K y 0 = PMF.pure y)
    (hGen : IsBranchingRateGenerator K rate offspring) :
    ∀ (t : ℝ≥0) (q : ℝ), 0 < q →
      branchingLaplace K 1 t q < 1 := by
  intro t q hq
  have hmass :=
    Kyprianou.Ch01.positiveOneAncestorDiagonalMassAtFiniteTime
      rate hrate offspring K hSemi hInit hGen t
  exact Kyprianou.Ch01.pmfLaplaceStrictBelowOneOfPositiveOneAtom
    (K 1 t) q hq hmass
