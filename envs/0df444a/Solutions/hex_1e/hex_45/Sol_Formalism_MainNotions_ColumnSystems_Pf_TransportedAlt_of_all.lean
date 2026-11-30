-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.TransportedAlt.of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:28:06.117163+00:00
-- url     : https://prove2.me/submissions/e7ee6e20-f9f3-493f-9269-d2be377f4f96

import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported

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
namespace TransportedAlt
theorem _root_.solution {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc, P C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) : TransportedAlt P :=
  fun _ _ => ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ =>
    ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ => h _ _ _ _ _ _ _ _ _ _⟩⟩⟩
end TransportedAlt
end Formalism.MainNotions.ColumnSystems.Pf
