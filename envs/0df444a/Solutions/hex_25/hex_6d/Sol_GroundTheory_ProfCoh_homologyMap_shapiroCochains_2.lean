-- Prove2me | solution 2 for GroundTheory.ProfCoh.homologyMap_shapiroCochains
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:09:14.283512+00:00
-- url     : https://prove2.me/submissions/eeaf91e0-fa71-4930-b747-2236b78ed983

import Mathlib
import Definitions.hex_01.hex_9b.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_Cohomology
import Definitions.hex_f4.hex_6e.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConjHomotopy
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_a4.hex_ef.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_Homotopy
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
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (V : OpenSubgroup G) (ι : H →ₜ* G) (N : Rep.{u} k (V : Subgroup G)) [IsDiscreteRep N]
omit [CompactSpace H]
theorem solution (n : ℕ) :
    HomologicalComplex.homologyMap (shapiroCochains V N) n = shapiroMap V N n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
