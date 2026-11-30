-- Prove2me | solution 1 for GlobalTheory.EZ.Cone.eps_bop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:25:18.7439+00:00
-- url     : https://prove2.me/submissions/6cd3510e-406e-4c78-aefc-860c558163cb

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
theorem _root_.solution {a b : ℕ} (α : (Δ 0) ⟶ (Δ a)) (β : (Δ 0) ⟶ (Δ b)) : eps a b (bop α β) = 1 := by
  exact Finsupp.liftAddHom_apply_single _ _ _
end GlobalTheory.EZ.Cone
