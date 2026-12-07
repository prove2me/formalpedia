-- Prove2me | solution 2 for GroundTheory.GroupCoh.rightUnitor_hom_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:43.556946+00:00
-- url     : https://prove2.me/submissions/05f4ab36-ab86-4416-a7df-387f111e91f9

import Mathlib
import Definitions.hex_fc.hex_6c.Def_GroundTheory_TateCohomology_CupCochains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
universe u
open CategoryTheory MonoidalCategory TensorProduct
open GroundTheory GroundTheory.GroupCoh
variable {k G : Type u} [CommRing k] [Group G]
variable {A B : Rep k G} {p q n : ℕ}
theorem solution (X : Rep k G) (a : X) (c : k) :
    (ρ_ X).hom.hom ((a ⊗ₜ[k] c : (X ⊗ 𝟙_ (Rep k G) : Rep k G))) = c • a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
