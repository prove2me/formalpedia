-- Prove2me | solution 1 for GlobalTheory.Mem.HostFrames.diagSpaces_setW0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:41.004978+00:00
-- url     : https://prove2.me/submissions/036d4a8b-c428-4837-a109-74aeb15eb474

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver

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
theorem _root_.solution (h : DiagSpaces S) (Z : HSpace E) (hZ : Z.SigOK) :
    DiagSpaces (setW0 S Z hZ) ∧ (setW0 S Z hZ).W 0 = Z := by
  obtain ⟨hs, h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨hs, h1, h2, h3, fun j a b => ?_, h5⟩, rfl⟩
  match j, a, b with
  | j + 1, a, b => exact h4 (j + 1) a b
end GlobalTheory.Mem.HostFrames
