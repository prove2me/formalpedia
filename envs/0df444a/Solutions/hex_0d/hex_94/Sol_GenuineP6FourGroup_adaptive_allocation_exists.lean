-- Prove2me | solution 1 for GenuineP6FourGroup.adaptive_allocation_exists
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T17:02:36.350044+00:00
-- url     : https://prove2.me/submissions/0751c0f0-4631-41a9-897e-0b2df92bcbdc

import Definitions.hex_38.hex_24.Def_T69LegacyP6Allocation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open GenuineP6FourGroup
set_option maxRecDepth 10000

private theorem share_exists (u s : ℝ) (hu : 0 ≤ u) (hs : 0 ≤ s) (hsu : s ≤ u) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r * u = s := by
  by_cases hz : u = 0
  · have hs0 : s = 0 := by linarith
    exact ⟨0, by norm_num, by norm_num, by simp [hz, hs0]⟩
  · have hp : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
    refine ⟨s / u, div_nonneg hs hu, (div_le_one hp).2 hsu, ?_⟩
    exact div_mul_cancel₀ s hz

private def allocate (y : HeadVector) (r s : ℝ) : Law := fun q e =>
  if e.val < 3 then
    if q.val = 0 then r * y e else if q.val = 1 then (1 - r) * y e else 0
  else if e.val < 6 then
    if q.val = 2 then r * y e else if q.val = 3 then (1 - r) * y e else 0
  else if e.val < 8 then
    if q.val = 0 then s * y e else if q.val = 2 then (1 - s) * y e else 0
  else
    if q.val = 1 then s * y e else if q.val = 3 then (1 - s) * y e else 0

set_option maxHeartbeats 10000000 in
theorem solution : AdaptiveAllocationStatement := by
  intro y hy htotal hcapacity
  let a : ℝ := y 0 + y 1 + y 2
  let b : ℝ := y 3 + y 4 + y 5
  let c : ℝ := y 6 + y 7
  let d : ℝ := y 8 + y 9
  have hsum : a + b + c + d = 1 := by
    simp only [totalOne, Fin.sum_univ_succ, Fin.sum_univ_zero] at htotal
    change y 0 + (y 1 + (y 2 + (y 3 + (y 4 + (y 5 +
      (y 6 + (y 7 + (y 8 + (y 9 + 0))))))))) = 1 at htotal
    dsimp [a, b, c, d]
    linarith
  have hca := hcapacity (0 : Group)
  have hcb := hcapacity (1 : Group)
  have hcc := hcapacity (2 : Group)
  have hcd := hcapacity (3 : Group)
  norm_num [groupMass, headGroup, groupA, groupB, groupC, groupD,
    Fin.sum_univ_succ] at hca hcb hcc hcd
  have h22 : (⟨2, by decide⟩ : Group) = 2 := by decide
  have h32 : (⟨3, by decide⟩ : Group) ≠ 2 := by decide
  have h23 : (⟨2, by decide⟩ : Group) ≠ 3 := by decide
  have h33 : (⟨3, by decide⟩ : Group) = 3 := by decide
  simp only [show (0 : Group) ≠ 2 by decide, show (1 : Group) ≠ 2 by decide,
    h22, h32, if_false, if_true, zero_add, add_zero] at hcc
  simp only [show (0 : Group) ≠ 3 by decide, show (1 : Group) ≠ 3 by decide,
    h23, h33, if_false, if_true, zero_add, add_zero] at hcd
  change y 0 + (y 1 + y 2) ≤ (1 / 2 : ℝ) at hca
  change y 3 + (y 4 + y 5) ≤ (1 / 2 : ℝ) at hcb
  change y 6 + y 7 ≤ (1 / 2 : ℝ) at hcc
  change y 8 + y 9 ≤ (1 / 2 : ℝ) at hcd
  have ha : a ≤ (1 / 2 : ℝ) := by dsimp [a]; linarith
  have hb : b ≤ (1 / 2 : ℝ) := by dsimp [b]; linarith
  have hc : c ≤ (1 / 2 : ℝ) := by dsimp [c]; linarith
  have hd : d ≤ (1 / 2 : ℝ) := by dsimp [d]; linarith
  have hab0 : 0 ≤ a + b := by dsimp [a, b]; linarith [hy 0, hy 1, hy 2, hy 3, hy 4, hy 5]
  have hcd0 : 0 ≤ c + d := by dsimp [c, d]; linarith [hy 6, hy 7, hy 8, hy 9]
  obtain ⟨r, hr0, hr1, hr⟩ := share_exists (a + b) (1 / 2 - c) hab0 (by linarith) (by linarith)
  obtain ⟨s, hs0, hs1, hs⟩ := share_exists (c + d) (1 / 2 - a) hcd0 (by linarith) (by linarith)
  have hr' : 0 ≤ 1 - r := by linarith
  have hs' : 0 ≤ 1 - s := by linarith
  refine ⟨allocate y r s, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro q e
      fin_cases q <;> fin_cases e <;> norm_num [allocate] <;>
        first | exact mul_nonneg hr0 (hy _) | exact mul_nonneg hr' (hy _) |
          exact mul_nonneg hs0 (hy _) | exact mul_nonneg hs' (hy _)
    · intro q e hnot
      fin_cases q <;> fin_cases e <;> norm_num [allocate, available] at *
    · simp [lawTotalOne, allocate, Fin.sum_univ_succ]
      dsimp [a, b, c, d] at hsum
      nlinarith [hsum]
  · constructor
    · simp [stage4Marginal, stage4Is12, allocate, Fin.sum_univ_succ]
      dsimp [a, b, c, d] at hr
      nlinarith [hr]
    · simp [stage5Marginal, stage5Is23, allocate, Fin.sum_univ_succ]
      dsimp [a, b, c, d] at hs
      nlinarith [hs]
  · intro e
    fin_cases e <;> simp [headMarginal, allocate, Fin.sum_univ_succ] <;> ring
