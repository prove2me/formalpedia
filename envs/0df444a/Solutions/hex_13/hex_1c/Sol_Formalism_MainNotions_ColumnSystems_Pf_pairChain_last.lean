-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pairChain_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:26:36.55492+00:00
-- url     : https://prove2.me/submissions/e138ff1c-fe77-4bcd-8a2e-54378e43efec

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
theorem _root_.solution {s r : ℕ} (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ) :
    pairChain mu lam ⟨2 * s + 1, by omega⟩ = lam := by
  unfold pairChain
  exact dif_neg (Nat.lt_irrefl _)
end Formalism.MainNotions.ColumnSystems.Pf
