-- Prove2me | solution 3 for Malliavin.adaptedMono_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:51:54.150296+00:00
-- url     : https://prove2.me/submissions/f5d7422a-f020-46c3-9680-1272179c9097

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold RandomL2; first | rfl | simp_all | ring | omega | grind | aesop)
