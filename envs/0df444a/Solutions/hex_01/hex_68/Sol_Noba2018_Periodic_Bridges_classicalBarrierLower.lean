-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalBarrierLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:19:36.97358+00:00
-- url     : https://prove2.me/submissions/32a19c97-e20a-41db-aac7-c4bc3c783b6d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f7.hex_75.Thm_Loeffen2008_Full_proposition_one
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hSmooth : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ x ≥ 0, ENNReal.ofReal (barrierValue W (classicalBarrier W) x) ≤ valueFunction L q x := by
  letI : 𝓕.IsRightContinuous := hL.2.1
  intro x hx
  obtain ⟨hAdm,hVal⟩ := Loeffen2008.Full.proposition_one L hL.1 hL.2.2 q hq W hW hSmooth
    (classicalBarrier W) x ENNReal.toReal_nonneg hx
  rw [← hVal]
  unfold valueFunction
  exact le_iSup_of_le (barrierStrategy L x (classicalBarrier W)) (le_iSup_of_le hAdm le_rfl)
