-- Prove2me | solution 1 for Noba2018.Periodic.remark4_2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:51:23.006533+00:00
-- url     : https://prove2.me/submissions/b2c23f5e-5e25-4ce4-9a77-c58033db7c17

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b6.hex_f4.Thm_Noba2018_Periodic_scale_preliminaries
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_98.hex_37.Thm_Noba2018_Periodic_proposition4_1
import Theorems.hex_bb.hex_88.Thm_Noba2018_Periodic_zeroBarrierCriterionOfOrigin

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    candidate L q r W = 0 ↔
      (0 < L.σ ∧ r ≤ L.σ^2/2*phi L (q+r)^2) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) < ⊤ ∧
        phi L (q+r)^2 ≥ r*((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2+
          phi L (q+r)/L.drift)) := by
  have H := scale_preliminaries L hL q r hq hr W V hW hV
  rcases H with ⟨_,_,_,_,hWbv,hWubv,hG,hI,hF,_,_⟩
  have hslope := (remark3_2 L hL q r hq hr W V hW hV hcm).2.2.2.2.1
  have hP := proposition4_1 L hL q r hq hr W V hW hV hcm
  have hsel : candidate L q r W = 0 ↔ ¬ hPositiveAtZero L q r W := by
    constructor
    · intro hz hpos
      exact (ne_of_gt (hP.2.2.1 hpos).1) hz
    · intro hn
      exact (hP.2.2.2 hn).1
  refine zeroBarrierCriterionOfOrigin L q r hr W hsel hWbv hWubv ?_ ?_ ?_
  · intro hσ
    exact hslope.trans (hG hσ)
  · intro hσ htop
    exact hslope.trans (hI hσ htop)
  · intro hσ hfin
    exact hslope.trans (hF hσ hfin)
