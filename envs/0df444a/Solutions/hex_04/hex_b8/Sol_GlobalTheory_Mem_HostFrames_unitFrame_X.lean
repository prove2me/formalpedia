-- Prove2me | solution 1 for GlobalTheory.Mem.HostFrames.unitFrame_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:20:35.516225+00:00
-- url     : https://prove2.me/submissions/b65c6586-290c-4479-8911-fa709b30e703

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver
import Theorems.hex_c6.hex_19.Thm_GlobalTheory_Mem_HostFrames_unitFrame_stdSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.EX GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {S : Spaces R F E}
namespace GlobalTheory.Mem.HostFrames
theorem _root_.solution (h : DiagSpaces S) (j : ℕ) : UnitFrame (S.X j) := by
  obtain ⟨hs, hX, -, -, -, -⟩ := h
  rw [hX]; exact unitFrame_stdSpace hs _ _ _
end GlobalTheory.Mem.HostFrames
