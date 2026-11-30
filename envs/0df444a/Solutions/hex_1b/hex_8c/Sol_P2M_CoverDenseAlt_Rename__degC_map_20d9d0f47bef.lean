-- Prove2me | solution 1 for P2M_CoverDenseAlt_Rename__degC_map_20d9d0f47bef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:37.197545+00:00
-- url     : https://prove2.me/submissions/7c823845-74cf-42c4-8b00-0a8be6bb6822

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
namespace CoverDenseAlt.Rename₂
theorem _root_.solution (V : Ideal (MRing ι)) : degC (V.map (ren e)) = degC V :=
  Nat.card_congr (projEquiv e V)
end CoverDenseAlt.Rename₂
