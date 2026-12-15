-- Prove2me | solution 1 for BrownOzawa517.beta_iff_approx
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:53:50.758362+00:00
-- url     : https://prove2.me/submissions/95595e0f-5bde-4129-acbc-8e6d86a6b467

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.hex_86.hex_19.Def_BrownOzawa_BrownOzawa517

universe u v

section
noncomputable section
namespace BrownOzawa517
variable {G : Type u} [Group G]

theorem translate_isometry (s : G) : Isometry (translate s) := by
  apply Isometry.of_dist_eq
  intro p q
  change dist (translate s p).val (translate s q).val = dist p.val q.val
  have hp : 0 < (1 : ENNReal).toReal := by simp
  rw [dist_eq_norm, dist_eq_norm, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp (p.val-q.val)]
  exact congrArg (fun r : ℝ => r ^ (1 / (1 : ENNReal).toReal))
    ((Equiv.mulLeft s⁻¹).tsum_eq (fun t => ‖(p.val - q.val) t‖ ^ (1 : ENNReal).toReal))

variable [TopologicalSpace G] [DiscreteTopology G]

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

end BrownOzawa517
end

end

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]
theorem solution :
    AmenableAction G (StoneCech G) ↔ CompactRangeApprox G := by
  constructor
  · intro h F ε hε
    obtain ⟨m, hm, ha⟩ := h F ε hε
    refine ⟨m ∘ stoneCechUnit, Set.range m, isCompact_range hm,
      fun t => Set.mem_range_self _, fun s hs t => ?_⟩
    change dist (m (stoneCechUnit (s*t))) (translate s (m (stoneCechUnit t))) < ε
    rw [← left_unit]
    exact ha s hs (stoneCechUnit t)
  · intro h F ε hε
    obtain ⟨m, K, hk, hm, ha⟩ := h F (ε/2) (half_pos hε)
    let : CompactSpace K := isCompact_iff_compactSpace.mp hk
    have hc : Continuous (fun t => (⟨m t, hm t⟩ : K)) := continuous_of_discreteTopology
    let f : StoneCech G → Prob G := fun p => (stoneCechExtend hc p).val
    have hf : Continuous f := continuous_subtype_val.comp (continuous_stoneCechExtend hc)
    have hu (t : G) : f (stoneCechUnit t) = m t := by simp [f]
    refine ⟨f, hf, fun s hs p => ?_⟩
    -- The closed bound ε/2 survives extension from the dense image of G.
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    change dist (f (left s p)) (translate s (f p)) ≤ ε / 2
    refine denseRange_stoneCechUnit.induction_on p
      (isClosed_le ((hf.comp (continuous_left s)).dist
        ((translate_isometry s).continuous.comp hf)) continuous_const) ?_
    intro t
    rw [left_unit, hu, hu]
    exact (ha s hs t).le
