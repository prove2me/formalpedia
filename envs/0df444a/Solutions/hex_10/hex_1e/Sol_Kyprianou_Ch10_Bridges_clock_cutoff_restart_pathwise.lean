-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.clock_cutoff_restart_pathwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:37:12.922109+00:00
-- url     : https://prove2.me/submissions/4b60ff2f-67fb-4bb3-8e45-33fca5ca789c

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_8a.hex_e6.Thm_Kyprianou_Ch10_Bridges_clock_kernel_add
import Theorems.hex_0f.hex_ff.Thm_Kyprianou_Ch10_Bridges_strict_negative_entry_decomposes_after_clean_past
import Theorems.hex_6a.hex_59.Thm_Kyprianou_Ch10_Bridges_reflected_first_hitting_matches_negative_entry
import Theorems.hex_2b.hex_88.Thm_Kyprianou_Ch10_Bridges_rational_path_passage_measurable

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges

theorem solution {Ω : Type} (X : Time → Ω → ℝ) (w : Ω)
    (hX : ∀ s : Time, ContinuousWithinAt (fun r => X r w) (Ici s) s)
    (t q : Time) :
    letI := Classical.propDecidable
    let v := fun r => X t w - X (t+r) w
    let R := sInf ((fun a : ℚ => (Real.toNNReal (a : ℝ) : Mass)) ''
      {a : ℚ | X t w < v (Real.toNNReal (a : ℝ))})
    expNegMass q (t : Mass) - expNegMass q (Levy.firstStrictNegative X w) =
      if (∀ s : Time, s < t → 0 ≤ X s w) ∧ 0 ≤ X t w then
        expNegMass q (t : Mass) * (1 - expNegMass q R)
      else 0 := by
  classical
  let v := fun r => X t w - X (t+r) w
  let R := sInf ((fun a : ℚ => (Real.toNNReal (a : ℝ) : Mass)) ''
    {a : ℚ | X t w < v (Real.toNNReal (a : ℝ))})
  have hK := clock_kernel_add q
  dsimp only
  by_cases h : (∀ s : Time, s < t → 0 ≤ X s w) ∧ 0 ≤ X t w
  · rw [if_pos h]
    let Y := fun s => X (t+s)
    have hv : ∀ s : Time, ContinuousWithinAt v (Ici s) s := by
      intro s
      have hA : ContinuousAt (fun r : Time => t+r) s :=
        (continuous_const.add continuous_id).continuousAt
      exact continuousWithinAt_const.sub ((hX (t+s)).comp hA.continuousWithinAt
        (fun r hr => by change t+s ≤ t+r; exact add_le_add_right (show s ≤ r from hr) t))
    have hhit := reflected_first_hitting_matches_negative_entry Y w (X t w) h.2 (by simp [Y])
    have hR : R = (show Mass from Kyprianou.Ch03.firstHittingTime (fun u (_ : Unit) => v u)
        (Ioi (X t w)) ()) :=
      (rational_path_passage_measurable).2 (X t w) v (by simpa [v] using h.2) hv
    have heq : R = Levy.firstStrictNegative Y w := by
      rw [hR]
      -- The reflected path evaluated at a single sample equals v.
      have hh : (show Mass from Kyprianou.Ch03.firstHittingTime
          (fun u w => Y 0 w - Y u w) (Ioi (X t w)) w) =
          (show Mass from Kyprianou.Ch03.firstHittingTime
            (fun u (_ : Unit) => v u) (Ioi (X t w)) ()) := by
        unfold Kyprianou.Ch03.firstHittingTime
        simp [Y,v]
        rfl
      exact hh.symm.trans hhit
    rw [strict_negative_entry_decomposes_after_clean_past X w t h.1]
    change expNegMass q (t : Mass) - expNegMass q ((t : Mass) + Levy.firstStrictNegative Y w) = _
    rw [← heq,hK.1,ENNReal.mul_sub (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hK.2.2 _)),mul_one]
  · rw [if_neg h]
    apply tsub_eq_zero_of_le
    apply hK.2.1
    have hex : ∃ s : Time, s ≤ t ∧ X s w < 0 := by
      by_contra! hn
      exact h ⟨fun s hs => hn s hs.le,hn t le_rfl⟩
    obtain ⟨s,hs,hneg⟩ := hex
    exact (sInf_le (show (s : Mass) ∈ {u : Mass | u ≠ ⊤ ∧ X u.toNNReal w < 0} from
      ⟨ENNReal.coe_ne_top,by simpa using hneg⟩)).trans (ENNReal.coe_le_coe.mpr hs)
