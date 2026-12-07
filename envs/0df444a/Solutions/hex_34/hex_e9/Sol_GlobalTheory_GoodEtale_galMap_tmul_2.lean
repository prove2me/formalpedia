-- Prove2me | solution 2 for GlobalTheory.GoodEtale.galMap_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:37:11.919133+00:00
-- url     : https://prove2.me/submissions/32626a63-bc08-4d80-a726-70e55abb52aa

import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_ca.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMapGalElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GoodEtale
variable {R C O G : Type} [CommRing R] [CommRing C] [Algebra R C] [CommRing O] [Algebra R O] [Group G]
theorem solution (act : G →* (C ≃ₐ[R] C)) (σ : C →ₐ[R] O) (o : O) (c : C) (g : G) :
    galMap act σ (o ⊗ₜ c) g = o * σ (act g c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
