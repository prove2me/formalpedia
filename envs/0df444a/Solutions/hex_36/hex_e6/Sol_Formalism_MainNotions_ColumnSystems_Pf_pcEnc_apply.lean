-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pcEnc_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:15:31.248032+00:00
-- url     : https://prove2.me/submissions/ef3ac13d-3c7d-4fd9-b032-ba3ea4fcdaac

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount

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
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {K s : ℕ} (v : Fin K → ℤ) (q : Fin (2 * s + 1)) (i : Fin K) (hs : pcPosition K s q.val = i.val) :
    pcEnc K s v q = v i := by
  unfold pcEnc
  rw [dif_pos (by rw [hs]; exact i.2)]
  congr 1
  exact Fin.ext hs
end Formalism.MainNotions.ColumnSystems.Pf
