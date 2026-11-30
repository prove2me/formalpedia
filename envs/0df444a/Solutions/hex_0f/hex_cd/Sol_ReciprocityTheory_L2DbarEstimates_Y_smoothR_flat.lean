-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.smoothR_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:53:57.994305+00:00
-- url     : https://prove2.me/submissions/3c8dfb40-3006-4b3a-a5b3-65af049cac96

import Definitions.hex_90.hex_70.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatCalc
import Definitions.hex_b9.hex_1b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLocA
import Definitions.hex_aa.hex_12.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLoc
import Theorems.hex_85.hex_4d.Thm_ReciprocityTheory_L2DbarEstimates_Y_smooth_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal Pointwise Matrix
noncomputable section
universe u
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La] (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ} {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ} (hD : A.D0 L w w0 s) (hF : A.Flat w0 s De) (φ : Y → ℝ)
    (hφ : ∀ x ∈ A.Mset w0 s De, ∃ i, x ∈ (A.chart i).source ∧
      ContDiffAt ℝ ∞ (φ ∘ (A.chart i).symm) (A.chart i x)) :
    SmoothR n (flatStein A hD hF).z (fun y : A.Mset w0 s De => φ y) := by

  unfold SmoothR
  exact smooth_flat A hD hF (fun y => (φ y : ℂ)) fun x hx => by
    obtain ⟨i, hi, h⟩ := hφ x hx
    exact ⟨i, hi, Complex.ofRealCLM.contDiff.contDiffAt.comp _ h⟩
end ReciprocityTheory.L2DbarEstimates.Y
