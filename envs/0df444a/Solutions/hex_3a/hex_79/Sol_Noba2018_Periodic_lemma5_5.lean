-- Prove2me | solution 1 for Noba2018.Periodic.lemma5_5
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:56:55.757902+00:00
-- url     : https://prove2.me/submissions/aed5df5c-a1e3-49f3-a8af-feeab859d2b9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_12.hex_45.Thm_Noba2018_Periodic_profile_regular_domain
import Theorems.hex_98.hex_37.Thm_Noba2018_Periodic_proposition4_1
import Theorems.hex_46.hex_b1.Thm_Noba2018_Periodic_proposition5_1
import Theorems.hex_49.hex_76.Thm_Noba2018_Periodic_interventionFromSlopes
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    let b := candidate L q r W
    let f := profile L q r W V b
    ∀ x ≥ 0, intervention f x =
      if x ≤ b then 0 else x-b+f b-f x := by
  have hb : 0 ≤ candidate L q r W :=
    (proposition4_1 L hL q r hq hr W V hW hV hcm).1
  obtain ⟨hc,hd⟩ :=
    (profile_regular_domain L hL q r hq hr W V hW hV hcm).1 _ hb
  have H := proposition5_1 L hL q r hq hr W V hW hV hcm
  exact interventionFromSlopes _ _ hb hc
    (fun x hx => (hd.differentiableOn (by decide) x hx).differentiableAt (Ioi_mem_nhds hx))
    H.1 (fun x hx => (H.2 x hx).2)


