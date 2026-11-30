-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FarRegularityLevels.levS_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:56:46.868156+00:00
-- url     : https://prove2.me/submissions/0bd2f56a-0955-48fd-b5a2-db2785003827

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FarRegOfLktUnitIneqFarNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FarRegularityLevels
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (rhoC rhoN lowK nsq vNormSq)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FarRegularityLevels
theorem _root_.solution (y : ℕ → ℝ) (L : ℝ) : Monotone (levS y L) := by
  classical
  intro a b hab
  exact card_le_card (filter_subset_filter _ (range_mono hab))
end GlobalTheory.CompanionTheory.FarRegularityLevels
