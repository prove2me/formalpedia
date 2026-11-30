-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RightRule.rightRule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:40:59.907337+00:00
-- url     : https://prove2.me/submissions/634cc7c2-c312-429f-b0f8-37def2c32523

import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_87.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentRightRule
import Theorems.hex_14.hex_8b.Thm_GlobalTheory_CompanionTheory_RightRule_path_ok
import Theorems.hex_b3.hex_4b.Thm_GlobalTheory_CompanionTheory_RightRule_base_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RightRule
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RightRule
theorem _root_.solution : CompanionTheory.RgExh.Dec.N.RightRule := by
  intro n ε H _ _ _ σ D E hK χ ss hσ i u X hX g hg
  exact path_ok ss ⟨D, E, hK.gl⟩ (baseCoef σ D (i.1 : H)) χ i.2 (base_ok hK hσ _) u X hX g hg
end GlobalTheory.CompanionTheory.RightRule
