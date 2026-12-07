-- Prove2me | solution 2 for GroundTheory.ProfCoh.mem_mackeySubgroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:17:21.310216+00:00
-- url     : https://prove2.me/submissions/d355111b-f6a8-495c-8d8a-9bdead15222e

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
theorem solution (x : G) (h : H) :
    h ∈ mackeySubgroup U ι x ↔ x * ι h * x⁻¹ ∈ U := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
