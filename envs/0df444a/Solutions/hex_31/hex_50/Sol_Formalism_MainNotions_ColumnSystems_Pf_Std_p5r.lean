-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.p5r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:25:06.770036+00:00
-- url     : https://prove2.me/submissions/41f5ee59-8a32-4288-9a62-1b0a595d7dba

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds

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
open Formalism.MainNotions.ColumnSystems.Pf.Std
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf.Std
theorem _root_.solution (S : Std C0 Cde CE1 CE2 H X) : (5 : ℝ) ≤ X.p := by
  exact_mod_cast S.p5
end Formalism.MainNotions.ColumnSystems.Pf.Std
