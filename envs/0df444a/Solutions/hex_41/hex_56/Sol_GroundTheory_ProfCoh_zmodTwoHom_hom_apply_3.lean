-- Prove2me | solution 3 for GroundTheory.ProfCoh.zmodTwoHom_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:58:36.1931+00:00
-- url     : https://prove2.me/submissions/3d7754d9-3250-40cf-b716-43eeb4a09b3e

import Mathlib
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_ef.hex_6c.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {W : Type u} [Group W]
theorem solution (N : Rep.{u} (ULift.{u} ℤ) W) (m : N) (hm : 2 • m = 0)
    (hfix : ∀ w : W, N.ρ w m = m) (a : zmodRep.{u} W 2) :
    (zmodTwoHom N m hm hfix).hom a = zmodTwoAddHom m hm (ULift.down a) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold zmodTwoHom; try unfold zmodTwoAddHom; try unfold ULift.down; first | rfl | simp_all | ring | omega | grind | aesop)
