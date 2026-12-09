-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.rightScaleRegularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:59:38.338538+00:00
-- url     : https://prove2.me/submissions/aa76355e-cbe0-42cd-aaee-f56d9fb95e36

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.Order.LeftRight

open Filter Set
open scoped Topology
noncomputable section

open scoped Classical in
theorem solution (W : ℝ → ℝ) (d : ℝ)
    (hC : ContinuousOn W (Ici 0)) (hC1 : ContDiffOn ℝ 1 W (Ioi 0))
    (hlim : Tendsto (deriv W) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    let D (x : ℝ) := if x = 0 then d else deriv W x
    (∀ x ≥ 0, HasDerivWithinAt W (D x) (Ici 0) x) ∧ ContinuousOn D (Ici 0) := by
  classical
  dsimp only
  let D (x : ℝ) := if x = 0 then d else deriv W x
  have ha (x : ℝ) (hx : 0 < x) : HasDerivAt W (deriv W x) x :=
    ((hC1.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hW0 := hasDerivWithinAt_Ici_of_tendsto_deriv
    (hC1.differentiableOn (by norm_num)) ((hC 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self)
    self_mem_nhdsWithin hlim
  refine ⟨?_,?_⟩
  · intro x hx
    rcases hx.eq_or_lt with he|hx
    · have h : x=0 := he.symm
      subst x
      change HasDerivWithinAt W (D 0) (Ici 0) 0
      rw [show D 0 = d from if_pos rfl]
      exact hW0
    · simpa only [D,if_neg hx.ne'] using (ha x hx).hasDerivWithinAt
  · intro x hx
    rcases (mem_Ici.mp hx).eq_or_lt with he|hx'
    · have h : x=0 := he.symm
      subst x
      change ContinuousWithinAt D (Ici 0) 0
      apply continuousWithinAt_Ioi_iff_Ici.mp
      change Tendsto D (𝓝[>] (0:ℝ)) (𝓝 (D 0))
      rw [show D 0 = d from if_pos rfl]
      have hM : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi 0 := self_mem_nhdsWithin
      exact hlim.congr' (hM.mono (fun x hx => (if_neg (mem_Ioi.mp hx).ne').symm))
    · have hdC := hC1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
      apply ((hdC x hx').continuousAt (Ioi_mem_nhds hx')).continuousWithinAt.congr_of_eventuallyEq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx')] with y hy
        exact if_neg (mem_Ioi.mp hy).ne'
      · exact if_neg hx'.ne'
