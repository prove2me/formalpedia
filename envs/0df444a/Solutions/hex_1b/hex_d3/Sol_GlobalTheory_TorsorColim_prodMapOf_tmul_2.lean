-- Prove2me | solution 2 for GlobalTheory.TorsorColim.prodMapOf_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:19:38.125178+00:00
-- url     : https://prove2.me/submissions/1a34f8d8-67bc-410f-9ae0-727f33d74638

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TorsorColim
theorem solution (B D : Type) [CommRing B] [CommRing D] [Algebra B D] (q : ℕ)
    (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D)) (x y : D) (g : Multiplicative (ZMod q)) :
    prodMapOf B D q act (x ⊗ₜ[B] y) g = x * act g y := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
