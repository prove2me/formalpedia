-- Prove2me | solution 1 for GlobalTheory.LoopC.LatChain.mem_L0sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:32:35.359803+00:00
-- url     : https://prove2.me/submissions/992a9da4-c976-4dd8-9897-d187fe0fbfbe

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_45.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LiftedFlagLatticeChainSpans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.LatChain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T T' : E} {Λ : Submodule (𝓞 E) S.V}
namespace GlobalTheory.LoopC.LatChain
theorem _root_.solution {F : LFlag S r T} {x : S.V} (hx : x ∈ Lrep Λ F) (hz : S.hT F.fl.z x = 0) :
    x ∈ L0sub Λ F :=
  ⟨⟨Submodule.mem_sup_left hx, hx.2⟩, hz⟩
end GlobalTheory.LoopC.LatChain
