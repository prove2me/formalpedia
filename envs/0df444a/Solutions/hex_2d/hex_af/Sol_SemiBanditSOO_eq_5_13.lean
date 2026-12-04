-- Prove2me | solution 1 for SemiBanditSOO.eq_5_13
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:53:33.229879+00:00
-- url     : https://prove2.me/submissions/6b29b1f1-a6b0-4833-b30f-2d3a14864111

import Mathlib
import Definitions.hex_2f.hex_0f.Def_SemiBanditSOO_Model
import Definitions.hex_7e.hex_ec.Def_SemiBanditSOO_LevelSet
import Definitions.hex_ca.hex_99.Def_SemiBanditSOO_ConfidenceSet
import Definitions.hex_11.hex_4b.Def_SemiBanditSOO_OptimisticDP
import Definitions.hex_4d.hex_c2.Def_SemiBanditSOO_Algorithm

open MeasureTheory

open SemiBanditSOO

namespace SBAux

theorem harm (N : ℕ → ℕ) (a : ℕ → ℝ) (T : ℕ) (h0 : N 0 = 0)
    (ha : ∀ t < T, (a t = 0 ∧ N t ≤ N (t + 1)) ∨ (a t = 1 ∧ N (t + 1) = N t + 1))
    (hstep : ∀ t < T, N (t + 1) ≤ N t + 1) :
    ∑ t ∈ Finset.range T, a t / ((N t : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / k := by
  have key : ∀ n ≤ T, ∑ t ∈ Finset.range n, a t / ((N t : ℝ) + 1) ≤
      ∑ k ∈ Finset.Icc 1 (N n), (1 : ℝ) / k ∧ N n ≤ n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [h0]
      simp
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      refine ⟨?_, by have := hstep n (by omega); omega⟩
      rw [Finset.sum_range_succ]
      rcases ha n (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, zero_div, add_zero]
        exact ih1.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc le_rfl h2) (fun k _ _ => by positivity))
      · rw [h1, h2, Finset.sum_Icc_succ_top (by omega)]
        push_cast
        linarith
  obtain ⟨h1, h2⟩ := key T le_rfl
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl h2) (fun k _ _ => by positivity))

theorem harm2 (T : ℕ) : ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / k = ((harmonic T : ℚ) : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega), harmonic_succ, ih]
    push_cast
    rw [one_div]

theorem len_facts {n : ℕ} {dom : Fin n → Set ℝ} {V : Type} [LinearOrder V]
    (Pb : Problem n dom V) (Λ : ℝ) (T : ℕ) (ω : Fin T → Obs dom) (i : Fin n) (t : ℕ)
    (h : t < T) :
    (i ∈ Pb.obs (Pb.roundLeaf Λ (Pb.samplesAt Λ T ω t) (ω ⟨t, h⟩)) →
        (Pb.samplesAt Λ T ω (t + 1) i).length = (Pb.samplesAt Λ T ω t i).length + 1) ∧
      (Pb.samplesAt Λ T ω t i).length ≤ (Pb.samplesAt Λ T ω (t + 1) i).length ∧
      (Pb.samplesAt Λ T ω (t + 1) i).length ≤ (Pb.samplesAt Λ T ω t i).length + 1 := by
  refine ⟨fun hJ => ?_, ?_, ?_⟩
  · simp only [Problem.samplesAt, dif_pos h, List.length_append]
    simp [hJ]
  · simp only [Problem.samplesAt, dif_pos h, List.length_append]
    exact Nat.le_add_right _ _
  · simp only [Problem.samplesAt, dif_pos h, List.length_append]
    split_ifs <;> simp

end SBAux

open Classical in
theorem solution {n : ℕ} {dom : Fin n → Set ℝ} {V : Type} [Fintype V] [LinearOrder V]
    (Pb : Problem n dom V) (T : ℕ) (δ : ℝ) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ω : Fin T → Obs dom) (i : Fin n) :
    ∑ t : Fin T, (if Pb.revealedOnEdge T δ ω t i then (1 : ℝ) else 0) /
        ((Pb.samplesAt (Lam n T δ) T ω t i).length + 1) ≤
      ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / k ∧
    ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / k ≤ 1 + Real.log T := by
  refine ⟨?_, by rw [SBAux.harm2]; exact harmonic_le_one_add_log T⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, N = fun t => (Pb.samplesAt (Lam n T δ) T ω t i).length :=
    ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun t =>
      if h : t < T then (if Pb.revealedOnEdge T δ ω ⟨t, h⟩ i then (1 : ℝ) else 0) else 0 :=
    ⟨_, rfl⟩
  have e : ∑ t : Fin T, (if Pb.revealedOnEdge T δ ω t i then (1 : ℝ) else 0) /
        ((Pb.samplesAt (Lam n T δ) T ω t i).length + 1) =
      ∑ t : Fin T, (fun t : ℕ => a t / ((N t : ℝ) + 1)) t := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [ha, hN]
    simp only [dif_pos t.2]
  rw [e, Fin.sum_univ_eq_sum_range (fun t : ℕ => a t / ((N t : ℝ) + 1)) T]
  apply SBAux.harm N a T
  · rw [hN]
    simp [Problem.samplesAt]
  · intro t ht
    obtain ⟨f1, f2, _⟩ := SBAux.len_facts Pb (Lam n T δ) T ω i t ht
    by_cases hr : Pb.revealedOnEdge T δ ω ⟨t, ht⟩ i
    · right
      refine ⟨by rw [ha]; simp [ht, hr], ?_⟩
      rw [hN]
      exact f1 hr.1
    · left
      refine ⟨by rw [ha]; simp [ht, hr], ?_⟩
      rw [hN]
      exact f2
  · intro t ht
    rw [hN]
    exact (SBAux.len_facts Pb (Lam n T δ) T ω i t ht).2.2
