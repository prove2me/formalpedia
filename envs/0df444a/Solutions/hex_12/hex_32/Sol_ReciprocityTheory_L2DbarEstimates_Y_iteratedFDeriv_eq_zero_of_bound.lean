-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.iteratedFDeriv_eq_zero_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T16:17:54.913935+00:00
-- url     : https://prove2.me/submissions/039f88a7-f654-4e40-a7fe-dd58198108eb

import Definitions.hex_d5.hex_2f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_GROWCountStatement
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_43.hex_a1.Def_Lemmata_CharacterDirections_Cdir
import Definitions.hex_50.hex_2c.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_IteratedFDerivEqZeroOfIsBigO
import Theorems.hex_eb.hex_42.Thm_ReciprocityTheory_L2DbarEstimates_Y_iteratedFDeriv_eq_zero_of_isBigO_alt
import Theorems.hex_64.hex_1e.Thm_ReciprocityTheory_L2DbarEstimates_contDiffOn_of_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas Asymptotics Metric Set
open scoped ContDiff ENNReal Pointwise Matrix
noncomputable section
universe u
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution {n : ℕ} (g : V n → ℂ) (U : Set (V n)) (v0 : V n)
    (hU : IsOpen U) (hv : v0 ∈ U) (hg : DifferentiableOn ℂ g U) (m : ℕ)
    (hO : ∃ C : ℝ, ∀ᶠ v in 𝓝 v0, ‖g v‖ ≤ C * ‖v - v0‖ ^ (m + 1)) :
    ∀ k ≤ m, iteratedFDeriv ℂ k g v0 = 0 := by
  intro k hk
  have hc := contDiffOn_of_differentiableOn n g U hU hg
  obtain ⟨C, hC⟩ := hO
  have hO' : g =O[𝓝 v0] fun v => ‖v - v0‖ ^ (m + 1) := by
    rw [isBigO_iff]
    exact ⟨C, hC.mono fun v hv => by rwa [norm_pow, norm_norm]⟩
  exact iteratedFDeriv_eq_zero_of_isBigO_alt m g U v0 hU hv hc hO' k hk
end ReciprocityTheory.L2DbarEstimates.Y
