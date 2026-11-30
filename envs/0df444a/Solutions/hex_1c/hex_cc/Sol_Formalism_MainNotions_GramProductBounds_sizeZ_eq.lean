-- Prove2me | solution 1 for Formalism.MainNotions.GramProductBounds.sizeZ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:44:03.095051+00:00
-- url     : https://prove2.me/submissions/c0b23a06-f5ef-4b8d-bcbc-513b82c89f14

import Definitions.hex_2c.hex_3d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfPositive
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.GramProductBounds
theorem _root_.solution (b C : ℝ) (Z : GramM D) : Cnt.sizeZ D b C Z = ∏ τ, Pt D b C Z τ := rfl
end Formalism.MainNotions.GramProductBounds
