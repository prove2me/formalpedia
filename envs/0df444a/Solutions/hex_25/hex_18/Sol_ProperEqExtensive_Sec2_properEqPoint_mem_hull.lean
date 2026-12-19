-- Prove2me | solution 1 for ProperEqExtensive.Sec2.properEqPoint_mem_hull
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:32:52.901552+00:00
-- url     : https://prove2.me/submissions/22d074cf-389e-4e80-9185-dffed37f1e95

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properEqPoint_mem_hull' {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (G : VGame ι κ) (x : ∀ i, κ i → ℝ) (hx : G.IsProperEqPoint x) :
    ∀ i, x i ∈ convexHull ℝ (G.V i : Set (κ i → ℝ)) := by
  obtain ⟨π, ⟨πt, εt, -, -, hlim, hπt⟩, hxπ⟩ := hx
  intro i
  have hc : ∀ s : ↥(G.V i), Tendsto (fun t => πt t i s) atTop (𝓝 (π i s)) := fun s =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) s
  have hnn : ∀ s, 0 ≤ π i s := fun s =>
    ge_of_tendsto (hc s) (Eventually.of_forall fun t => ((hπt t i).1.1 s).le)
  have hsum : ∑ s, π i s = 1 := by
    have h1 : Tendsto (fun t => ∑ s, πt t i s) atTop (𝓝 (∑ s, π i s)) :=
      tendsto_finsetSum _ fun s _ => hc s
    have h2 : (fun t => ∑ s, πt t i s) = fun _ => (1 : ℝ) := funext fun t => (hπt t i).1.2
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  rw [hxπ i]
  unfold VGame.expect
  exact (convex_convexHull ℝ _).sum_mem (fun s _ => hnn s) hsum
    (fun s _ => subset_convexHull ℝ _ s.2)

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (G : VGame ι κ) (x : ∀ i, κ i → ℝ) (hx : G.IsProperEqPoint x) :
    ∀ i, x i ∈ convexHull ℝ (G.V i : Set (κ i → ℝ)) :=
  ProperEqExtensive.Sec2.properEqPoint_mem_hull' G x hx
