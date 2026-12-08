-- Prove2me | solution 1 for Noba2018.Periodic.lemma5_2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:58:14.691688+00:00
-- url     : https://prove2.me/submissions/a8697b29-b2b9-44e2-a4e4-bd26dcd3fb77

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_7f.hex_bd.Thm_Noba2018_Periodic_Bridges_actualScaleHarmonicNoStanding
import Theorems.hex_3e.hex_d4.Thm_Noba2018_Periodic_Bridges_firstScalePrimitiveNoStanding
import Theorems.hex_31.hex_50.Thm_Noba2018_Periodic_Bridges_secondScalePrimitiveNoStanding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    ∀ y > 0,
      discountedGenerator L q V y = r*V y ∧
      discountedGenerator L q (Wbar V) y = 1+r*Wbar V y ∧
      discountedGenerator L q (Wdouble V) y = y+r*Wdouble V y := by
  have hd : 0 < q+r := add_pos hq hr
  have hν : L.ν ≪ volume := by
    obtain ⟨f,hf,_⟩ := hcm
    rw [hf.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hVreg := (Noba2018.Periodic.remark3_2 L hL q r hq hr W V hW hV hcm).2.2.2.1
  have hV2 : ContDiffOn ℝ 2 V (Ioi 0) := hVreg.of_le (by simp)
  have hV1 : ContDiffOn ℝ 1 V (Ioi 0) := hV2.of_le (by norm_num)
  intro y hy
  have h0 := (Noba2018.Periodic.Bridges.actualScaleHarmonicNoStanding L hL (q+r) hd V hV
    hν hV2 y hy).2
  have h1 := Noba2018.Periodic.Bridges.firstScalePrimitiveNoStanding L hL (q+r) hd V hV
    hV1 y hy
  have h2 := Noba2018.Periodic.Bridges.secondScalePrimitiveNoStanding L hL (q+r) hd V hV y hy
  unfold discountedGenerator at *
  constructor
  · linarith
  constructor <;> linarith
