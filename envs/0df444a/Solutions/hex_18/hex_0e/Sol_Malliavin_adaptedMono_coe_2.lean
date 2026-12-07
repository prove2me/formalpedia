-- Prove2me | solution 2 for Malliavin.adaptedMono_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:53:30.253911+00:00
-- url     : https://prove2.me/submissions/fd38b376-1d9f-43bc-86a5-32c8720f9c06

import Definitions.hex_cd.hex_86.Def_Malliavin_ElementaryIto
import Definitions.hex_c3.hex_d2.Def_Malliavin_PredictableDensity
import Definitions.hex_31.hex_2b.Def_Malliavin_ItoConstruction
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
omit [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [BorelSpace W]
    [SecondCountableTopology W] [IsGaussian P]
theorem solution
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) {a c : ℝ≥0} (hac : a ≤ c)
    (Z : lpMeas ℝ ℝ (𝓕 a) 2 P) :
    (adaptedMono 𝓕 hac Z : RandomL2 P) = (Z : RandomL2 P) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
