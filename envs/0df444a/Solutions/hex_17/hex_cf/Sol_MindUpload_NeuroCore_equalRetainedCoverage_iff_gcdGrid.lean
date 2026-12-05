-- Prove2me | solution 1 for MindUpload.NeuroCore.equalRetainedCoverage_iff_gcdGrid
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T09:02:36.252332+00:00
-- url     : https://prove2.me/submissions/47b47a88-d385-4ed9-9fd4-f4b0db879d89

import Mathlib.Data.Nat.GCD.Basic
namespace MindUpload.NeuroCore

theorem equalRetainedCoverage_iff_gcdGrid
    (nA nB dA dB xA xB : ℕ) (hA : 0 < nA) (hB : 0 < nB)
    (hdA : dA ≤ nA) (hdB : dB ≤ nB) :
    let g := nA.gcd nB
    let a := nA / g
    let b := nB / g
    (xA ≤ dA ∧ xB ≤ dB ∧ xA * nB = xB * nA) ↔
      ∃ m : ℕ, m ≤ g ∧ m ≤ min (dA / a) (dB / b) ∧ xA = m * a ∧ xB = m * b := by
  intro g a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hA
  have hnA : nA = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left nA nB)).symm
  have hnB : nB = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right nA nB)).symm
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have ha : 0 < a := Nat.div_pos (Nat.gcd_le_left _ hA) hg
  have hb : 0 < b := Nat.div_pos (Nat.gcd_le_right _ hB) hg
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : xA * b = xB * a := by
      rw [hnA, hnB, Nat.mul_left_comm xA, Nat.mul_left_comm xB] at h3
      exact Nat.eq_of_mul_eq_mul_left hg h3
    have hdvd : a ∣ xA := by
      have : a ∣ xA * b := ⟨xB, by rw [h4, Nat.mul_comm]⟩
      exact hcop.dvd_of_dvd_mul_right this
    obtain ⟨m, hm⟩ := hdvd
    have hxB : xB = m * b := by
      have : a * xB = a * (m * b) := by
        rw [Nat.mul_comm a xB, ← h4, hm, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left ha this
    have hma : m * a = xA := by rw [hm, Nat.mul_comm]
    refine ⟨m, ?_, ?_, hma.symm, hxB⟩
    · have : m * a ≤ g * a := by rw [← hnA, hma]; exact Nat.le_trans h1 hdA
      exact Nat.le_of_mul_le_mul_right this ha
    · refine Nat.le_min.2 ⟨?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le ha).2 (by rw [hma]; exact h1)
      · exact (Nat.le_div_iff_mul_le hb).2 (by rw [← hxB]; exact h2)
  · rintro ⟨m, _, hm2, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le ha).1 (Nat.le_trans hm2 (Nat.min_le_left _ _))
    · exact (Nat.le_div_iff_mul_le hb).1 (Nat.le_trans hm2 (Nat.min_le_right _ _))
    · rw [hnA, hnB]; ac_rfl
end MindUpload.NeuroCore

open MindUpload.NeuroCore in
theorem solution
    (nA nB dA dB xA xB : ℕ) (hA : 0 < nA) (hB : 0 < nB)
    (hdA : dA ≤ nA) (hdB : dB ≤ nB) :
    let g := nA.gcd nB
    let a := nA / g
    let b := nB / g
    (xA ≤ dA ∧ xB ≤ dB ∧ xA * nB = xB * nA) ↔
      ∃ m : ℕ, m ≤ g ∧ m ≤ min (dA / a) (dB / b) ∧ xA = m * a ∧ xB = m * b :=
  MindUpload.NeuroCore.equalRetainedCoverage_iff_gcdGrid nA nB dA dB xA xB hA hB hdA hdB
