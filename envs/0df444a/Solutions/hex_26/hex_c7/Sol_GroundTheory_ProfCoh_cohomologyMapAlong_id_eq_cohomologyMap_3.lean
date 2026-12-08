-- Prove2me | solution 3 for GroundTheory.ProfCoh.cohomologyMapAlong_id_eq_cohomologyMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:45:03.608192+00:00
-- url     : https://prove2.me/submissions/6413be48-3ad3-4ccc-9e13-0a6d2fd62dfd

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
theorem solution (f : A ⟶ B) (n : ℕ) :
    cohomologyMapAlong (MonoidHom.id G) continuous_id f n = cohomologyMap f n := by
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
  | (try unfold cohomologyMapAlong; try unfold MonoidHom.id; try unfold continuous_id; first | rfl | omega | ring | norm_num | simp_all | grind)
