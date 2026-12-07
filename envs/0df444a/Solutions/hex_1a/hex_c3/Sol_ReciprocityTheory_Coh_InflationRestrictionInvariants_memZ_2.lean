-- Prove2me | solution 2 for ReciprocityTheory.Coh.InflationRestrictionInvariants.memZ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:58.573815+00:00
-- url     : https://prove2.me/submissions/e0987ff9-f754-4500-b3b3-859b773db8bf

import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_b9.hex_07.Def_ReciprocityTheory_GroupCohomology_LowHolds
import Definitions.hex_e5.hex_b2.Def_ReciprocityTheory_GroupCohomology_InnerHolds
import Definitions.hex_9a.hex_58.Def_ReciprocityTheory_GroupCohomology_InfRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh ReciprocityTheory.Coh.InflationRestrictionInvariants
open ReciprocityTheory.Gal Cx Function
universe u
noncomputable section
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem solution {A : Cx R} {n : ℕ} (x : A.X n) : x ∈ A.Z n ↔ A.d n x = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
