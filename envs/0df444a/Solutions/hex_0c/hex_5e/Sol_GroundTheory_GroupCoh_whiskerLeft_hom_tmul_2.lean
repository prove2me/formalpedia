-- Prove2me | solution 2 for GroundTheory.GroupCoh.whiskerLeft_hom_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:26.59565+00:00
-- url     : https://prove2.me/submissions/858c3800-b64b-46a1-86d1-44954577bcc7

import Mathlib
import Definitions.hex_74.hex_a5.Def_GroundTheory_TateCohomology_InducedNorm
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
import Definitions.hex_ab.hex_b8.Def_GroundTheory_TateCohomology_TateConnecting
import Definitions.hex_44.hex_56.Def_GroundTheory_TateCohomology_AugmentationSES
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (k G)
variable {k G}
variable (k G)
variable {k G}
variable {A B : Rep.{u} k G}
theorem solution (Y : Rep.{u} k G) (f : A ⟶ B) (y : Y) (a : A) :
    (Y ◁ f).hom (y ⊗ₜ[k] a : (Y ⊗ A : Rep k G)) = y ⊗ₜ[k] f.hom a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
