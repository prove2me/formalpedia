-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_1_arbitrary_travel_times
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:33:07.775542+00:00
-- url     : https://prove2.me/submissions/7742b2e8-6451-4018-bbb3-6eb41cd12109

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_9f.hex_e1.Thm_CarbonPricingTraffic_corollary_4_1

namespace CarbonPricingTraffic.C41A

open Classical

/-- A linear function `x ↦ ⟨a, x⟩` is a convex potential of the constant field `a`. -/
lemma linear_potential {N : Inst} (a : N.Flow) :
    IsConvexPotential N.feasible (fun x => ∑ ip, a ip * x ip) (fun _ => a) := by
  let L : N.Flow →L[ℝ] ℝ := ∑ ip, a ip • (ContinuousLinearMap.proj ip : N.Flow →L[ℝ] ℝ)
  have hL : ∀ x, L x = ∑ ip, a ip * x ip := by
    intro x; simp [L]
  have hLf : (fun x : N.Flow => ∑ ip, a ip * x ip) = L := funext fun x => (hL x).symm
  have hint : (interior (Set.Ici (0 : N.Flow))).Nonempty := by
    refine ⟨fun _ => 1, mem_interior.2 ⟨Set.pi Set.univ fun _ => Set.Ioi 0, ?_, ?_, ?_⟩⟩
    · intro y hy ip; exact le_of_lt (hy ip (Set.mem_univ _))
    · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
    · intro ip _; simp
  have huniq : UniqueDiffOn ℝ (Set.Ici (0 : N.Flow)) := uniqueDiffOn_convex (convex_Ici 0) hint
  refine ⟨⟨?_, fun x hx k => ?_⟩, ?_⟩
  · rw [hLf]; exact L.differentiable.differentiableOn
  · rw [hLf, (L.hasFDerivAt.hasFDerivWithinAt).fderivWithin (huniq x (fun ip => hx.1 ip)), hL]
    simp [Pi.single_apply]
  · rw [hLf]; exact L.convexOn (convex_Ici 0)

end CarbonPricingTraffic.C41A

open CarbonPricingTraffic CarbonPricingTraffic.C41A in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) (B : J → ℝ)
    (hB : N.ParetoMinimal (Inst.constExt g0) B) :
    ∀ x ∈ N.feasible,
      (N.FlowImplementable τ (Inst.constExt g0) x ∧ N.Respects (Inst.constExt g0) B x) ↔
        (N.Respects (Inst.constExt g0) B x ∧
          ∀ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y →
            ∑ ip, τ x ip * x ip ≤ ∑ ip, τ x ip * y ip) := by
  classical
  intro x hx
  set c : N.Flow := τ x with hc
  have hpot := linear_potential (N := N) c
  have key := corollary_4_1 N (fun _ => c) (fun y => ∑ ip, c ip * y ip) hpot g0 hg0 B hB x hx
  constructor
  · intro h
    have hopt := key.1 h
    exact ⟨h.2, fun y hy hyB => hopt.2 y ⟨hy, hyB⟩⟩
  · rintro ⟨hxB, hvi⟩
    exact key.2 ⟨⟨hx, hxB⟩, fun y hy => hvi y hy.1 hy.2⟩
