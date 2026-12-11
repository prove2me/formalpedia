-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actual_height_tail_bounds_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:52:57.444842+00:00
-- url     : https://prove2.me/submissions/604548c3-06a7-4094-b1f3-be0a1958ea65

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch08.StageB.actual_height_tail_bounds
-- Original proof   : submission a90c1212-3329-464d-a36f-4937c5dd8fce by WillR (2026-11-23T08:04:54.783621+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of WillR.
--

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_85.hex_ad.Thm_Kyprianou_Ch08_StageB_actual_height_tail_positivity_independent
import Theorems.hex_4e.hex_5a.Thm_Kyprianou_Ch08_StageB_actual_height_tail_unit_cap_independent
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (q : ℝ) (hq : 0 ≤ q) :
    ∀ h : ℝ, 0 < h →
      0 < (∫ ω in {ω | NoDrawdownBeforeUpcrossing D.X 1 h ω},
        Real.exp (Phi ψ q * 1) * discountedAt q (tauPlus D.X 1 ω) ∂P) ∧
      (∫ ω in {ω | NoDrawdownBeforeUpcrossing D.X 1 h ω},
        Real.exp (Phi ψ q * 1) * discountedAt q (tauPlus D.X 1 ω) ∂P) ≤ 1  := by
  intro h hh
  exact ⟨
    Kyprianou.Ch08.StageB.actual_height_tail_positivity_independent
      P D ψ W hψ hW q hq h hh,
    Kyprianou.Ch08.StageB.actual_height_tail_unit_cap_independent
      P D ψ W hψ hW q hq h hh⟩
