-- Prove2me | solution 1 for P2M_GroundTheory_GroupCoh_tateCup___left_7b2ba62b5fc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T08:45:10.976475+00:00
-- url     : https://prove2.me/submissions/b2d231d8-173d-4a34-8055-91d0f78d1ec8

import Mathlib
import Definitions.hex_66.hex_3e.Def_GroundTheory_TateCohomology_CupTateShift
import Definitions.hex_de.hex_8b.Def_GroundTheory_TateCohomology_CupTate
import Theorems.hex_8c.hex_e9.Thm_GroundTheory_GroupCoh_tateCup_connecting_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory groupCohomology
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
namespace GroundTheory.GroupCoh
theorem _root_.solution {E : ShortComplex (Rep.{u} k G)} (hE : E.ShortExact) (B : Rep.{u} k G)
    (hEB : (E.map (tensorRight B)).ShortExact) (p q r : ℤ) (h : p + q = r)
    (a : tateCohomology E.X₃ p) (b : tateCohomology B q) :
    (TateCohomology.δ hEB r).hom (tateCup p q E.X₃ B r h a b) =
      tateCup (p + 1) q E.X₁ B (r + 1) (by omega) ((TateCohomology.δ hE p).hom a) b :=
  tateCup_connecting_left _ p q rfl hE B hEB r h a b
end GroundTheory.GroupCoh
