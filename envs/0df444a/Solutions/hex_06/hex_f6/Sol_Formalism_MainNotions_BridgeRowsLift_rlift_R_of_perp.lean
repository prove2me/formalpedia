-- Prove2me | solution 1 for Formalism.MainNotions.BridgeRowsLift.rlift_R_of_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:41:22.356926+00:00
-- url     : https://prove2.me/submissions/df43ae36-2290-47b0-ba04-1742fb4665b6

import Definitions.hex_d9.hex_9c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LisoSmulMem
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
import Definitions.hex_97.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LTheta
import Definitions.hex_4d.hex_a5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsLift
import Theorems.hex_0d.hex_13.Thm_P2M_Formalism_MainNotions_BridgeRowsLift_rlift_P__perp_5040a098af0b
import Theorems.hex_dd.hex_38.Thm_Formalism_MainNotions_BridgeRowsLift_rlift_R_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsLift
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module Formalism.MainNotions.BridgeLemma
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {X : Submodule E S.V} {P P' : S.V →ₗ[E] S.V}
namespace Formalism.MainNotions.BridgeRowsLift
theorem _root_.solution (h : rlift_Spl Λ X P P') {y : S.V} (hy : ∀ x ∈ X, S.hT x y = 0) :
    rlift_R P P' y = y - P y := by
  rw [rlift_R_apply, rlift_P'_perp h hy, sub_zero]
end Formalism.MainNotions.BridgeRowsLift
