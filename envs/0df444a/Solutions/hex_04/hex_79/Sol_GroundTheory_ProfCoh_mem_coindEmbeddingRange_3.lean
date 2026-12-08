-- Prove2me | solution 3 for GroundTheory.ProfCoh.mem_coindEmbeddingRange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:17:47.615064+00:00
-- url     : https://prove2.me/submissions/8a12c6ad-d7c2-43ac-9450-3eda858b4344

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
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold coindEmbedding; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
