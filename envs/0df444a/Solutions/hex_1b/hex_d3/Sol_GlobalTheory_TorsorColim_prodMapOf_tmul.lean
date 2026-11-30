-- Prove2me | solution 1 for GlobalTheory.TorsorColim.prodMapOf_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:49:24.781308+00:00
-- url     : https://prove2.me/submissions/7f91e00f-d86b-4c5c-95c5-53f3ae303399

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Theorems.hex_9c.hex_34.Thm_GlobalTheory_TorsorColim_bcAct_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsorColim.bcAct_tmul

set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TorsorColim
namespace GlobalTheory.TorsorColim
theorem _root_.solution (B D : Type) [CommRing B] [CommRing D] [Algebra B D] (q : ℕ)
    (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D)) (x y : D) (g : Multiplicative (ZMod q)) :
    prodMapOf B D q act (x ⊗ₜ[B] y) g = x * act g y := by
  simp [prodMapOf]
end GlobalTheory.TorsorColim
