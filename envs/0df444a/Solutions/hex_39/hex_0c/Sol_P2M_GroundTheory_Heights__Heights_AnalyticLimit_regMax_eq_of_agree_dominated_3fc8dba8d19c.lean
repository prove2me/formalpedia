-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_regMax_eq_of_agree_dominated_3fc8dba8d19c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:32:28.697158+00:00
-- url     : https://prove2.me/submissions/b8fac03a-aa40-4ae8-9eea-a64b231dd2ff

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_13.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGluedLocal
import Theorems.hex_85.hex_5f.Thm_ReciprocityTheory_AnForm_A_regMax_update
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax regMax_update)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errorWithLinear)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {e : ℝ} (he : 0 ≤ e) (J : Finset ι) (u v : ι → ℝ)
    (hJ : ∀ j ∈ J, u j = v j)
    (hu : ∀ j ∉ J, ∃ k ∈ J, u j + e ≤ u k)
    (hv : ∀ j ∉ J, ∃ k ∈ J, v j + e ≤ v k) :
    regMax e u = regMax e v := by
  have key : ∀ S : Finset ι, (∀ i ∈ S, i ∉ J) →
      regMax e (fun i => if i ∈ S then v i else u i) = regMax e u := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert j S hjS ih =>
      intro hS
      have hjJ : j ∉ J := hS j (Finset.mem_insert_self j S)
      have ih' := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
      set w : ι → ℝ := fun i => if i ∈ S then v i else u i with hw
      have hwJ : ∀ k ∈ J, w k = u k := by
        intro k hk
        have : k ∉ S := fun h => hS k (Finset.mem_insert_of_mem h) hk
        simp [hw, this]
      have hwj : w j = u j := by simp [hw, hjS]
      obtain ⟨k1, hk1J, hk1⟩ := hu j hjJ
      obtain ⟨k2, hk2J, hk2⟩ := hv j hjJ
      have hk1j : k1 ≠ j := fun h => hjJ (h ▸ hk1J)
      have hk2j : k2 ≠ j := fun h => hjJ (h ▸ hk2J)
      have e1 : regMax e (Function.update w j (min (u j) (v j))) = regMax e w := by
        apply regMax_update he w j k1 _ hk1j
        · rw [hwj, hwJ k1 hk1J]; exact hk1
        · rw [hwJ k1 hk1J]; linarith [min_le_left (u j) (v j)]
      have e2 : regMax e (Function.update (Function.update w j (min (u j) (v j))) j (v j)) =
          regMax e (Function.update w j (min (u j) (v j))) := by
        apply regMax_update he _ j k2 _ hk2j
        · rw [Function.update_self, Function.update_of_ne hk2j, hwJ k2 hk2J]
          linarith [min_le_right (u j) (v j), hJ k2 hk2J]
        · rw [Function.update_of_ne hk2j, hwJ k2 hk2J, hJ k2 hk2J]; exact hk2
      have hfun : (fun i => if i ∈ insert j S then v i else u i) =
          Function.update (Function.update w j (min (u j) (v j))) j (v j) := by
        funext i
        rw [Function.update_idem]
        by_cases hi : i = j
        · subst hi; simp
        · rw [Function.update_of_ne hi]; simp [hw, Finset.mem_insert, hi]
      rw [hfun, e2, e1, ih']
  have hall := key (Finset.univ.filter (fun i => i ∉ J)) (fun i hi => (Finset.mem_filter.1 hi).2)
  rw [← hall]
  congr 1
  funext i
  by_cases hi : i ∈ J
  · simp [hi, hJ i hi]
  · simp [hi]
end GroundTheory.Heights₂.Heights.AnalyticLimit
