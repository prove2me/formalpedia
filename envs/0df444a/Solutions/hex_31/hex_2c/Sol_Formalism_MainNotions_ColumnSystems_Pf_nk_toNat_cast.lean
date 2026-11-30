-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nk_toNat_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:53:59.120138+00:00
-- url     : https://prove2.me/submissions/4af1fef6-add2-46e1-b42d-ca1be9618182

import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent
import Definitions.hex_a9.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeBeyond
import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket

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
theorem _root_.solution (z : ℤ) (h : 0 ≤ z) : ((z.toNat : ℕ) : ℝ) = ((z : ℤ) : ℝ) := by
  have e := Int.toNat_of_nonneg h
  exact_mod_cast congrArg (Int.cast : ℤ → ℝ) e
end Formalism.MainNotions.ColumnSystems.Pf
