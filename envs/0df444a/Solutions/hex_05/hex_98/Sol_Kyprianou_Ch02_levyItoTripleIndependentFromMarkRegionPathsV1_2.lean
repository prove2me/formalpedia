-- Prove2me | solution 2 for Kyprianou.Ch02.levyItoTripleIndependentFromMarkRegionPathsV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T22:46:59.389811+00:00
-- url     : https://prove2.me/submissions/1814c267-73c6-422f-bb4f-219d3c9dbc9b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a0.hex_21.Thm_Kyprianou_Ch02_levyItoMarkRegionPairIndependentV1
import Theorems.hex_2c.hex_5a.Thm_Kyprianou_Ch02_threeIndependentOfPairIndepV1
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open scoped Topology

open Kyprianou Kyprianou.Ch02
open scoped BigOperators

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ)
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    [SigmaFinite levyMeasure]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (a : ℝ) (σ : ℝ≥0)
    (B : LevyStochCalc.Brownian.BrownianMotion P)
    (hDrivers : ProbabilityTheory.IndepFun
      (fun ω => fun (t : ℝ) => B.W t ω)
      (fun ω => N.N ω) P)
    (L S : Ω → ℝ≥0 → ℝ)
    (hL : Measurable[(⨆ C ∈ {C : Set (ℝ × ℝ) |
        C ⊆ ((Set.univ : Set ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}) ∧ MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω C) inferInstance)] L)
    (hS : Measurable[(⨆ C ∈ {C : Set (ℝ × ℝ) |
        C ⊆ ((Set.univ : Set ℝ) ×ˢ {x : ℝ | |x| < 1}) ∧ MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω C) inferInstance)] S) :
    IndependentLevyItoComponents P
      (fun (t : ℝ≥0) (ω : Ω) => (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ))
      (fun t ω => L ω t) (fun t ω => S ω t) := by
  obtain ⟨hGP, hLS⟩ :=
    Kyprianou.Ch02.levyItoMarkRegionPairIndependentV1 P levyMeasure hlevyMeasure
      N a σ B hDrivers L S hL hS
  unfold Kyprianou.IndependentLevyItoComponents
  convert Kyprianou.Ch02.threeIndependentOfPairIndepV1 P _ L S hGP hLS using 1
  funext i ω t
  fin_cases i <;> rfl
