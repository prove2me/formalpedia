-- Prove2me | solution 1 for Kyprianou.Ch08.gou_exit_congr_ae
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T15:23:29.531066+00:00
-- url     : https://prove2.me/submissions/eb238716-5795-44de-bdc9-3b5b5894253f

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_85.hex_9d.Thm_Kyprianou_Ch08_tauPlus_congr
import Theorems.hex_90.hex_9e.Thm_Kyprianou_Ch08_gou_path_congr
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M N : Kyprianou.Ch08.GOUInput Ω P} {y a : ℝ}
    (hmr : M.meanReversion = N.meanReversion)
    (hind : Kyprianou.Ch08.GOUIndistinguishable P M.stochasticIntegral N.stochasticIntegral),
    ∀ᵐ ω ∂P, Kyprianou.Ch08.GOUExit M y a ω = Kyprianou.Ch08.GOUExit N y a ω := by
  intro Ω _ P _ M N y a hmr hind
  unfold Kyprianou.Ch08.GOUIndistinguishable at hind
  filter_upwards [hind] with ω hω
  unfold Kyprianou.Ch08.GOUExit
  exact Kyprianou.Ch08.tauPlus_congr (X := Kyprianou.Ch08.GOUPath M y)
    (X' := Kyprianou.Ch08.GOUPath N y) (a := a) (ω := ω) (fun u =>
      Kyprianou.Ch08.gou_path_congr (M := M) (N := N) (y := y) (t := u) (ω := ω)
        hmr (fun s => hω s))
