-- Prove2me | solution 2 for GroundTheory.ProfCoh.mem_coindEmbeddingRange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:27.422829+00:00
-- url     : https://prove2.me/submissions/dfe5cd5f-31ab-4571-b867-014e52ab544e

import Mathlib
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_25.hex_f6.Def_GroundTheory_ProfiniteCohomology_CoinducedModules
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
open CategoryTheory Filter Topology
universe u
variable (k G : Type u) [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : Type u) [AddCommGroup X] [Module k X]
variable {k G}
theorem solution (A : Rep.{u} k G) [IsDiscreteRep A] (f : LocallyConstant G A) :
    f ∈ coindEmbeddingRange A ↔ ∃ a : A, (coindEmbedding A).hom a = f := by 
  exact Iff.rfl
