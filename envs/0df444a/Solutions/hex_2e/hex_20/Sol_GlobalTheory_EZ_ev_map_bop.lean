-- Prove2me | solution 1 for GlobalTheory.EZ.ev_map_bop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:19:40.372734+00:00
-- url     : https://prove2.me/submissions/0e117b95-f521-4ead-bca8-f2b31411a6fa

import Mathlib
import Definitions.hex_08.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeMulVecLe
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite AlgebraicTopology
open GlobalTheory GlobalTheory.EZ
variable {C : Type*} [Category* C] [Preadditive C]
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.EZ
theorem _root_.solution (Y : SimplicialObject (SimplicialObject C)) {n m p q : ℕ}
    (α : SimplexCategory.mk p ⟶ SimplexCategory.mk n) (β : SimplexCategory.mk q ⟶ SimplexCategory.mk m) :
    (ev Y).map (bop α β) =
      (Y.map α.op).app (op (SimplexCategory.mk m)) ≫ (Y.obj (op (SimplexCategory.mk p))).map β.op := by
  simp [ev, bop]
  rfl
end GlobalTheory.EZ
