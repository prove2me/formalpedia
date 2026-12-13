-- Prove2me | solution 2 for GroundTheory.ProfCoh.nestedLinearEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.358017+00:00
-- url     : https://prove2.me/submissions/9ce08e8d-21b0-4ebe-a5c3-4b6b3bed8c6c

import Mathlib
import Definitions.hex_98.hex_85.Def_GroundTheory_ProfiniteCohomology_BridgeNested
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
open CategoryTheory TopRep ContRepresentation
universe u v w
variable {k G : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (X : TopRep.{u} k G)
theorem solution (m : ℕ) (a : resolutionX X m) :
    nestedLinearEquiv X m a = nestedHomeomorph X m a := by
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
  | (try unfold nestedLinearEquiv; try unfold nestedHomeomorph; first | rfl | simp_all | ring | omega | grind | aesop)
