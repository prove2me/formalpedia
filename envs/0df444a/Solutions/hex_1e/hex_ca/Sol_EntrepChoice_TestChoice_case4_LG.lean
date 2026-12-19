-- Prove2me | solution 1 for EntrepChoice.TestChoice.case4_LG
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:40:39.077254+00:00
-- url     : https://prove2.me/submissions/faf85392-32a2-4dee-9979-c62f2d97d8d0

import Mathlib
import Definitions.hex_fb.hex_d5.Def_EntrepChoice_TestChoice_Setting

open EntrepChoice.TestChoice in
theorem solution (P : Params) (hP : Standing P) (T : Test) (hT : T.Valid) (hA : A1 P T) :
    sigMass P T .LG = P.p0 * (1 - P.e0) * (1 - T.lv) + (1 - P.p0) * P.e0 * T.ls ∧
    actVal P T .LG .implement = -(P.C * sigMass P T .LG) ∧
    actVal P T .LG .implement ≤ 0 ∧
    actVal P T .LG .switch = sigMass P T .LG * (P.e0 * p1 P T .LG * P.v - P.C) ∧
    actVal P T .LG .switch ≤ 0 ∧
    bestVal P T .LG = 0 := by
  obtain ⟨hp0, hp1, he0, he1, hv, hV, hc⟩ := hP
  obtain ⟨hl0, hl1, hs0, hs1⟩ := hT
  have lg := hA.lg_idea
  simp only [sigMass, ideaMass, sumStates, joint, prior, sigProb] at lg
  have hS : sigMass P T .LG = P.p0 * (1 - P.e0) * (1 - T.lv) + (1 - P.p0) * P.e0 * T.ls := by
    simp only [sigMass, sumStates, joint, prior, sigProb]; ring
  have hI : ideaMass P T .LG = P.p0 * (1 - P.e0) * (1 - T.lv) := by
    simp only [ideaMass, joint, prior, sigProb]; ring
  have hA1 : 0 ≤ P.p0 * (1 - P.e0) * (1 - T.lv) := by
    apply mul_nonneg (mul_nonneg hp0.le (by linarith)) (by linarith)
  have hA2 : 0 ≤ (1 - P.p0) * P.e0 * T.ls := by
    apply mul_nonneg (mul_nonneg (by linarith) he0.le) hs0
  have hC : P.C = P.e0 * P.p0 * P.v := by linarith
  have himp : actVal P T .LG .implement = -(P.C * sigMass P T .LG) := by
    rw [hS]; simp only [actVal, sumStates, joint, prior, sigProb, payoff]; ring
  have hsw0 : actVal P T .LG .switch =
      P.e0 * P.v * ideaMass P T .LG - P.C * sigMass P T .LG := by
    rw [hS, hI]; simp only [actVal, sumStates, joint, prior, sigProb, payoff]; ring
  have hCpos : 0 < P.C := by rw [hC]; positivity
  have himp_le : actVal P T .LG .implement ≤ 0 := by
    rw [himp, hS]; nlinarith [mul_nonneg hCpos.le (add_nonneg hA1 hA2)]
  have hsw_le : actVal P T .LG .switch ≤ 0 := by
    rw [hsw0, hI, hS, hC]
    have : 0 ≤ P.e0 * P.v := by positivity
    nlinarith [mul_le_mul_of_nonneg_left lg this]
  refine ⟨hS, himp, himp_le, ?_, hsw_le, ?_⟩
  · rw [hsw0]
    unfold p1
    by_cases h0 : sigMass P T .LG = 0
    · rw [h0]
      have : ideaMass P T .LG = 0 := by
        rw [hI]; rw [hS] at h0; linarith
      rw [this]; ring
    · field_simp
  · unfold bestVal
    have hab : actVal P T .LG .abandon = 0 := by
      simp only [actVal, sumStates, joint, prior, sigProb, payoff]; ring
    rw [hab, max_eq_right (le_trans hsw_le le_rfl), max_eq_right himp_le]
