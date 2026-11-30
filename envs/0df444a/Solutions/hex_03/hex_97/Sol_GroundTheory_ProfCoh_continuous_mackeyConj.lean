-- Prove2me | solution 1 for GroundTheory.ProfCoh.continuous_mackeyConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:49:49.938837+00:00
-- url     : https://prove2.me/submissions/2fa3c551-a30e-4e10-b3ae-00c0085cf892

import Mathlib
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs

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
open CategoryTheory
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G)
variable (N : Rep.{u} k U)
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  (V : OpenSubgroup G) {ι} (hι : Continuous ι)
include hι
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : G) : Continuous (mackeyConj (V : Subgroup G) ι x) :=
  Continuous.subtype_mk ((continuous_const.mul (hι.comp continuous_subtype_val)).mul
    continuous_const) _
end GroundTheory.ProfCoh
