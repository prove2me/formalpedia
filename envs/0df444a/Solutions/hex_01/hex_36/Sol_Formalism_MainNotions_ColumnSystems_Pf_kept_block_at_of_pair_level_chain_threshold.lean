-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kept_block_at_of_pair_level_chain_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:30.330028+00:00
-- url     : https://prove2.me/submissions/4ebd37b1-5db2-4fc9-a26e-122714a6affc

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (h1 : KeptPairAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc)
    (h2 : KeptLevelAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (h3 : KeptChainAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc)
    (h4 : KeptThresholdAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) : KeptBlockAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _inst hD hH hC j m hm hcm rz ry hd t ht
  exact ⟨⟨h1 X hD hH hC j m hm hcm rz ry hd t ht, rfl, rfl⟩, h2 X hD hH hC j m hm hcm rz ry hd t ht,
    h3 X hD hH hC j m hm hcm rz ry hd t ht, h4 X hD hH hC j m hm hcm rz ry hd t ht⟩
end Formalism.MainNotions.ColumnSystems.Pf
