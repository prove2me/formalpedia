-- Prove2me | solution 3 for GroundTheory.ProfCoh.OrderTwo.cochainOf_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:07:12.509286+00:00
-- url     : https://prove2.me/submissions/d9958835-4cc4-4103-b5fa-fe4d079aea4d

import Mathlib
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_5f.hex_6d.Def_GroundTheory_ProfiniteCohomology_RealPlaces_OrderTwo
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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
open GroundTheory.ProfCoh.OrderTwo
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]
theorem solution {i : ℕ} (a b : (cochainsComplex A).X i) :
    cochainOf A (a - b) = cochainOf A a - cochainOf A b := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cochainOf; first | rfl | omega | ring | norm_num | simp_all | grind)
