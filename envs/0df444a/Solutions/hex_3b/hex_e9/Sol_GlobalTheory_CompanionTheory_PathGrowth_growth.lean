-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PathGrowth.growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:43:47.807996+00:00
-- url     : https://prove2.me/submissions/ae95ab33-6e93-4777-b29c-cdc6c8a07fbd

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_76.hex_d4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GrowthStatement
import Theorems.hex_af.hex_c4.Thm_GlobalTheory_CompanionTheory_PathGrowth_lev_base
import Theorems.hex_f8.hex_4f.Thm_GlobalTheory_CompanionTheory_PathGrowth_lev_path

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PathGrowth
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PathGrowth
theorem _root_.solution : Growth := by
  intro n ε H _ _ _ σ D E hK χ ss hσ hsq
  refine ⟨(ss.length : ℝ), fun i u => ?_⟩
  have key := lev_path ε ss ⟨D, E, hK.gl⟩ (baseCoef σ D (i.1 : H)) χ i.2 0
    (fun u => lev_base ε σ D _ hσ hsq u) u
  rw [zero_add] at key
  exact key.2
end GlobalTheory.CompanionTheory.PathGrowth
