-- Prove2me | solution 1 for BipartiteVRM.Competitive.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:08:00.841432+00:00
-- url     : https://prove2.me/submissions/aeb63a6c-2f00-427a-8d78-33a76d996c14

import Theorems.hex_28.hex_89.Thm_BipartiteVRM_Competitive_execution_properties
import Theorems.hex_79.hex_fe.Thm_BipartiteVRM_Competitive_offline_attainment
import Theorems.hex_e7.hex_fd.Thm_BipartiteVRM_Competitive_lemma_2_1
import Theorems.hex_ac.hex_08.Thm_BipartiteVRM_Competitive_lemma_4_1
import Theorems.hex_9b.hex_63.Thm_BipartiteVRM_Competitive_Proof_waiting_bound

set_option autoImplicit false

universe uVRMgoal

open BipartiteVRM.Competitive

theorem main_empty_output {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule)
    (h0 : I.size = 0) : output I γ tie = [] := by
  classical
  have hR : I.requests = ∅ := Finset.card_eq_zero.mp h0
  have hS : I.servers = ∅ := by
    have := I.balanced; rw [hR] at this; exact Finset.card_eq_zero.mp this.symm
  have hitems : I.items = ∅ := by simp [Input.items, hR, hS]
  have hhalt : halted I γ (state I γ tie 0) := by
    have hfr : (reveal I initialView).freeRequests = ∅ := by
      simp [View.freeRequests, reveal, initialView]
    have hvis : (reveal I initialView).visible = ∅ := by
      simp [reveal, Input.arrived, hitems]
    refine ⟨?_, ?_⟩
    · simp [state, history, choices, hfr, hvis]
    · simp only [state, history, List.getLastD_cons, List.getLastD_nil]
      unfold nextTime nextArrival nextAlarm
      simp [hfr, hitems]
  have hstop : stopIndex I γ tie = 0 := by
    unfold stopIndex
    rw [dif_pos ⟨0, hhalt⟩]
    exact (Nat.find_eq_zero _).mpr hhalt
  simp [output, finalView, finalHistory, hstop, history, initialView]

theorem solution (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) :
    Causal.{uVRMgoal, uVRMgoal} γ tie ∧
    ∀ {X : Type uVRMgoal} [MetricSpace X] (I : Input X),
      ExecutionCorrect I γ tie ∧ OfflineAttained I ∧
      (I.size = 0 → output I γ tie = [] ∧ ALG I γ tie = 0 ∧ OPT I = 0) ∧
      (0 < I.size → ALG I γ tie ≤
        (2 + 2 * γ / (γ - 1)) *
          (1 + (γ + 1) * (1 + Real.log (I.size : ℝ))) * OPT I) ∧
      (γ = 2 → 0 < I.size → ALG I γ tie ≤
        (24 + 18 * Real.log (I.size : ℝ)) * OPT I) := by
  obtain ⟨hcaus, hexec⟩ := execution_properties.{uVRMgoal} γ hγ tie
  refine ⟨hcaus, ?_⟩
  intro X _ I
  obtain ⟨hatt, Mstar, hMstar⟩ := offline_attainment I
  have hOPT : OPT I = matchingDistance I Mstar := lemma_2_1 I Mstar hMstar
  have hcoef : 0 ≤ 2 + 2 * γ / (γ - 1) := by
    have : 0 < γ - 1 := by linarith
    positivity
  have hmain : 0 < I.size → ALG I γ tie ≤
      (2 + 2 * γ / (γ - 1)) * (1 + (γ + 1) * (1 + Real.log (I.size : ℝ))) * OPT I := by
    intro hm
    calc ALG I γ tie ≤ (2 + 2 * γ / (γ - 1)) * requestWaiting I γ tie := lemma_4_1 I γ hγ tie
      _ ≤ (2 + 2 * γ / (γ - 1)) * ((1 + (γ + 1) * (1 + Real.log (I.size : ℝ))) * OPT I) :=
          mul_le_mul_of_nonneg_left (Proof.waiting_bound I γ hγ tie hm) hcoef
      _ = _ := by ring
  refine ⟨hexec I, hatt, ?_, hmain, ?_⟩
  · intro h0
    have hout := main_empty_output I γ tie h0
    refine ⟨hout, ?_, ?_⟩
    · simp [ALG, hout]
    · rw [hOPT]
      have hR : I.requests = ∅ := Finset.card_eq_zero.mp h0
      have hM : Mstar = ∅ := by
        have := hMstar.1.2.1
        rw [hR, Finset.image_eq_empty] at this
        exact this
      simp [hM, matchingDistance]
  · intro h2 hm
    have := hmain hm
    subst h2
    convert this using 2
    norm_num
    ring
