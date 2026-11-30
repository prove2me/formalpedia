-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_scalar_budget_remaining_after_fixed_half_band_and_compact_interior
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T16:20:47.901303+00:00
-- url     : https://prove2.me/submissions/55e37b39-f1e5-4b33-b6b8-4a3b91287fd7

import Theorems.hex_52.hex_ef.Thm_HlawkaSchatten_LpThreshold_critical_sorted_low_max_outside_uniform_ball
import Theorems.hex_b0.hex_69.Thm_HlawkaSchatten_LpThreshold_critical_scalar_budget_near_half_enlarged_edge
import Theorems.hex_8a.hex_f6.Thm_HlawkaSchatten_LpThreshold_critical_scalar_budget_after_lowmax_and_edge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    let U := fun θ : ℝ => {d : ℝ | 0<d ∧ d≤1/25 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 1/2-d≤v 0 → v 0≤1/2 →
        (∀ i : Fin 3, θ*(1-v 0)≤v i.succ) → B v}
    let R := fun v : Fin 4 → ℝ =>
      1/10≤v 2/(1-v 3) ∧ v 0/(1-v 3)≤47/100
    let Z := {d : ℝ | 0<d ∧ d≤1/4 ∧ ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 0≤v 3 → v 3≤d →
        v 2≤v 1 → v 1≤v 0 → R v → B v}
    let T := {d : ℝ | 0<d ∧ d≤1/100 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → v 2≤v 1 → 7/100<v 2+v 3 →
        0≤v 3 → v 3≤d → 1/2-d≤v 0 → v 0≤1/2 → B v}
    let N := fun v : Fin 4 → ℝ => 47/97≤v 0/(1-v 3) ∧ 87/1250≤v 2/(1-v 3)
    let F := {d : ℝ | 0<d ∧ d≤1/4 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 0≤v 3 → v 3≤d →
        v 2≤v 1 → v 1≤v 0 → v 0≤1/2 → N v → B v}
    let A := {d : ℝ | 0<d ∧ d≤1/2500 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → 0≤v 3 → v 3≤d →
        v 2≤v 1 → v 1≤v 0 → v 0≤1/2 → 7/100<v 2+v 3 → B v}
    let δ := sSup A/2
    let η := sSup (U δ)/2
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 → 7/100<w 2+w 3 →
      (13/200 : ℝ)^2< (∑ i,(w i-1/4)^2) →
      ¬(∀ i,|w i-(![5/16, 3/10, 9/40, 13/80] : Fin 4 → ℝ) i|≤3/80) →
      ¬(∀ i,|w i-(![21/50, 11/50, 1/5, 4/25] : Fin 4 → ℝ) i|≤1/25) →
      w 0 < 1/2-sSup (U (w 3/(1-w 0)))/2 →
      ¬(R w ∧ w 3≤sSup Z/2) →
      ¬(w 3≤sSup T/2 ∧ 1/2-sSup T/2≤w 0) →
      ¬(3/8≤w 0 ∧ w 0≤23/50 ∧ 3/25≤w 3) →
      ¬(N w ∧ w 3≤sSup F/2) →
      ¬(29/100≤w 0 ∧ w 0≤49/100 ∧ 9/100≤w 3) →
      ¬(49/100≤w 0 ∧ 7/100≤w 3) →
      δ≤w 3 → w 0≤1/2-η → B w := by
  intro B U R Z T N F A δ η w hs hpos h32 h21 h10 hquarter hhalf hedge hball hcube₀ hcube₁
    hHalf hZero hSeam hBand hNear hCompact hFixed hδ hη
  by_cases hLow : w 0<29/100
  · exact HlawkaSchatten.LpThreshold.critical_sorted_low_max_outside_uniform_ball w hs h32 h21 h10 hquarter.le hLow hball
  by_cases hEdge : ((49/100≤w 0 ∧ w 2+w 3≤87/1000) ∨ (983/2000≤w 0 ∧ w 2+w 3≤9/100))
  · exact HlawkaSchatten.LpThreshold.critical_scalar_budget_near_half_enlarged_edge w hs hpos h32 h21 h10 hhalf.le hedge.le hEdge
  exact HlawkaSchatten.LpThreshold.critical_scalar_budget_after_lowmax_and_edge w hs hpos h32 h21 h10 hquarter hhalf hedge hball hcube₀ hcube₁
    hHalf hZero hSeam hBand hNear hCompact hFixed hδ hη (le_of_not_gt hLow) hEdge

#print axioms solution
