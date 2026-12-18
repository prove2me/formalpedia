-- Prove2me | solution 1 for GlobalTheory.T.smoothOfRelativeDimension_repFam_of_isQProjOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T07:23:16.523101+00:00
-- url     : https://prove2.me/submissions/497998d8-b47e-44a9-9f33-99daf13acc29

import Mathlib
import Definitions.hex_38.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimension
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
import Definitions.hex_d8.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionStatement
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_CM_TenDim_smoothOfRelativeDimension
import Theorems.hex_dc.hex_e1.Thm_GlobalTheory_FlagBundle_AffCover_smoothOfRelativeDimension
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_SiegDim_smoothOfRelativeDimension
import Theorems.hex_f2.hex_9b.Thm_GlobalTheory_UPel_HT_RepFam_smoothOfRelativeDimension
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → ∀ F : RepFam b N, IsQProjOver F.s → SmoothOfRelativeDimension (D.a * (D.n - 1)) F.s := by
  first | (exact @GlobalTheory.UPel.HT.RepFam.smoothOfRelativeDimension) | (exact GlobalTheory.UPel.HT.RepFam.smoothOfRelativeDimension) | (intros; apply GlobalTheory.UPel.HT.RepFam.smoothOfRelativeDimension  <;> assumption)
end _root_.GlobalTheory.T
