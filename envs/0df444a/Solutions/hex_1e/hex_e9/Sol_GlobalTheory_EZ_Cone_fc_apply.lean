-- Prove2me | solution 1 for GlobalTheory.EZ.Cone.fc_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:25:09.786316+00:00
-- url     : https://prove2.me/submissions/74d6c489-f9d8-49ce-8647-58746b0d2194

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
theorem _root_.solution (n m i : ℕ) (j : Fin (m + 1)) :
    ((fc n m i).toOrderHom j : ℕ) = min n (faceFun i j) := rfl
end GlobalTheory.EZ.Cone
