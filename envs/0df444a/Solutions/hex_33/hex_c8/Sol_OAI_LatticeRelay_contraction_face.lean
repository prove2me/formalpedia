-- Prove2me | solution 1 for OAI.LatticeRelay.contraction_face
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T20:14:52.363992+00:00
-- url     : https://prove2.me/submissions/f2952ba7-86c0-418d-8b66-cea4fa01b4a3

import Mathlib
import Definitions.hex_0b.hex_00.Def_CriticalZ3
import Definitions.hex_9b.hex_ae.Def_OAI_Probability_CriticalZ3_Basic
import Definitions.hex_59.hex_02.Def_OAI_Probability_CriticalZ3_ProductCylinder
import Definitions.hex_c7.hex_38.Def_OAI_Probability_CriticalZ3_Symmetry
import Definitions.hex_82.hex_3b.Def_OAI_Probability_CriticalZ3_QuarterFaces
import Definitions.hex_29.hex_59.Def_OAI_Probability_CriticalZ3_Resampling
import Definitions.hex_b6.hex_ae.Def_OAI_Probability_CriticalZ3_HyperedgeComparison
import Definitions.hex_1a.hex_ef.Def_OAI_Probability_CriticalZ3_LatticeGraph
import Definitions.hex_55.hex_67.Def_OAI_Probability_CriticalZ3_BoxGeometry
import Definitions.hex_02.hex_29.Def_OAI_Probability_CriticalZ3_LatticePaths
import Definitions.hex_fc.hex_d7.Def_OAI_Probability_CriticalZ3_EntryLayers
import Definitions.hex_98.hex_2d.Def_OAI_Probability_CriticalZ3_SeedTrials
import Definitions.hex_8e.hex_08.Def_OAI_Probability_CriticalZ3_Conditioning
import Definitions.hex_1b.hex_00.Def_OAI_Probability_CriticalZ3_ConditionalQuality
import Definitions.hex_b3.hex_6b.Def_OAI_Probability_CriticalZ3_TrialCounts
import Definitions.hex_c4.hex_76.Def_OAI_Probability_CriticalZ3_ShellProbability
import Definitions.hex_8d.hex_7d.Def_OAI_Probability_CriticalZ3_SeedQuality
import Definitions.hex_d7.hex_6d.Def_OAI_Probability_CriticalZ3_Scales
import Definitions.hex_a1.hex_ae.Def_OAI_Probability_CriticalZ3_Relay

open OAI OAI.LatticeRelay
open _root_.MeasureTheory ProbabilityTheory Classical Filter Topology
open scoped ENNReal BigOperators Matrix
open Set


theorem solution {r a : ℤ} (hr : 0 ≤ r) (ha : 0 ≤ a) (h : Fin 3)
    {u : Vertex}
    (hu : ∀ i, |u i| ≤ if i < h then 2*r+a else 4*r+a) :
    QuarterFace u (2*r) h (inward u) ⊆
      Rect 0 (fun i => if i ≤ h then 2*r+a else 4*r+a) := by
  rintro x ⟨hn, hi⟩
  simp only [Rect, Set.mem_setOf_eq, Pi.zero_apply, sub_zero]
  intro i
  by_cases hih : i = h
  · subst hih
    have hu' := hu i
    simp only [lt_irrefl, if_false] at hu'
    simp only [le_refl, if_true]
    unfold inward at hn
    rw [abs_le] at hu' ⊢
    by_cases hneg : u i < 0
    · simp only [hneg, decide_true, if_true] at hn; constructor <;> omega
    · simp only [hneg, decide_false, Bool.false_eq_true, if_false] at hn; constructor <;> omega
  · have hd := hi i hih
    have hu' := hu i
    unfold DirectedInterval inward at hd
    have hcase : (i < h ∧ i ≤ h) ∨ (¬ i < h ∧ ¬ i ≤ h) := by
      rcases lt_or_gt_of_ne hih with h1 | h1
      · exact Or.inl ⟨h1, h1.le⟩
      · exact Or.inr ⟨not_lt.mpr h1.le, not_le.mpr h1⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, if_true] at hu' ⊢
      rw [abs_le] at hu' ⊢
      by_cases hneg : u i < 0
      · simp only [hneg, decide_true, if_true] at hd; constructor <;> omega
      · simp only [hneg, decide_false, Bool.false_eq_true, if_false] at hd; constructor <;> omega
    · simp only [h1, h2, if_false] at hu' ⊢
      rw [abs_le] at hu' ⊢
      by_cases hneg : u i < 0
      · simp only [hneg, decide_true, if_true] at hd; constructor <;> omega
      · simp only [hneg, decide_false, Bool.false_eq_true, if_false] at hd; constructor <;> omega

