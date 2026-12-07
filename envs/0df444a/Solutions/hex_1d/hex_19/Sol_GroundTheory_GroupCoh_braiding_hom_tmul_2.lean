-- Prove2me | solution 2 for GroundTheory.GroupCoh.braiding_hom_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:34.07861+00:00
-- url     : https://prove2.me/submissions/1e826078-c324-48cb-8490-8d7de0970fbc

import Mathlib
import Definitions.hex_75.hex_13.Def_GroundTheory_TateCohomology_CupProduct
import Definitions.hex_77.hex_d0.Def_GroundTheory_TateCohomology_CochainReverse
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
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
open CategoryTheory MonoidalCategory TensorProduct groupCohomology
open GroundTheory GroundTheory.GroupCoh
variable {k G : Type u} [CommRing k] [Group G] {A B : Rep k G} {p q n : ℕ}
theorem solution (X Y : Rep k G) (a : X) (b : Y) :
    (β_ X Y).hom.hom ((a ⊗ₜ[k] b : (X ⊗ Y : Rep k G))) = b ⊗ₜ[k] a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
