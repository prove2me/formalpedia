-- Prove2me | solution 1 for BrownOzawa517.compact_iff_approx
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:55:42.114933+00:00
-- url     : https://prove2.me/submissions/592c527d-b014-42b2-a5d9-df75c876a735

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.hex_86.hex_19.Def_BrownOzawa_BrownOzawa517
import Theorems.hex_f8.hex_eb.Thm_BrownOzawa517_compact_iff_beta
import Theorems.hex_08.hex_08.Thm_BrownOzawa517_beta_iff_approx

universe u v

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]
theorem solution (G : Type u) [Group G] :
    HasCompactAmenableAction G ↔ CompactRangeApprox G := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  exact (compact_iff_beta (G := G)).trans beta_iff_approx
