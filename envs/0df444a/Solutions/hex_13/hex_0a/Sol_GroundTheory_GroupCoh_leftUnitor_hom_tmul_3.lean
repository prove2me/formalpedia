-- Prove2me | solution 3 for GroundTheory.GroupCoh.leftUnitor_hom_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:28.194136+00:00
-- url     : https://prove2.me/submissions/69246c11-47e0-4f6a-954f-128410e7f894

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Rep; first | rfl | ring | abel | norm_num | simp_all | grind)
