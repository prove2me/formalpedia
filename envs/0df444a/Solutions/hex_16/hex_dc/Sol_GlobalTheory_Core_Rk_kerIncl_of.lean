-- Prove2me | solution 1 for GlobalTheory.Core.Rk.kerIncl_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:41:14.381208+00:00
-- url     : https://prove2.me/submissions/4c543335-aff8-46f4-b86c-a74ec0c7da3c

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
theorem _root_.solution {Θ : Desc D u} (h : MIKer D u Θ) (h' : OntoP D u Θ) : KerIncl D u := by
  obtain ⟨FF, hi, h⟩ := h
  exact ⟨FF, hi, fun φ h0 => h' _ (h φ h0)⟩
end GlobalTheory.Core.Rk
