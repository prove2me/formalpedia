-- Prove2me | solution 1 for GlobalTheory.EZ.Cone.idc_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:25:20.976603+00:00
-- url     : https://prove2.me/submissions/c6fa60cd-58c5-4b93-abaf-c0fd365b0336

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitSectionAvoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Cone
local notation "Δ" n => SimplexCategory.mk n
namespace GlobalTheory.EZ.Cone
theorem _root_.solution (n m : ℕ) (j : Fin (m + 1)) :
    ((idc n m).toOrderHom j : ℕ) = min n j := rfl
end GlobalTheory.EZ.Cone
