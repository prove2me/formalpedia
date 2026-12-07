-- Prove2me | solution 2 for GroundTheory.GroupCoh.leftUnitor_hom_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:43.078486+00:00
-- url     : https://prove2.me/submissions/134ffb76-e1a3-4fc5-88b6-9c2e997be471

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
theorem solution (X : Rep k G) (c : k) (a : X) :
    (λ_ X).hom.hom ((c ⊗ₜ[k] a : (𝟙_ (Rep k G) ⊗ X : Rep k G))) = c • a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
