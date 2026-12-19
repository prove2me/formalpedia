-- Prove2me | solution 1 for ProperEqExtensive.Sec3.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:19:27.819006+00:00
-- url     : https://prove2.me/submissions/7960b9b8-6171-4eef-a2cb-a382f9f86805

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly
import Theorems.hex_f2.hex_af.Thm_ProperEqExtensive_Sec3_partX_vertex_t
import Theorems.hex_96.hex_53.Thm_ProperEqExtensive_Sec3_partX_vertex_pm1

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

lemma wz_bot {d : ℕ} (w : Fin d → ℤ) : wz w (Pi.single 0 1 : Fin (d + 1) → ℝ) = 0 := by
  unfold wz
  apply Finset.sum_eq_zero
  intro i _
  simp [Pi.single_apply, Fin.succ_ne_zero]

lemma wnorm1_nonneg {d : ℕ} (w : Fin d → ℤ) : 0 ≤ wnorm1 w :=
  Finset.sum_nonneg fun i _ => abs_nonneg _

lemma wz_ge {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ) (hs : s ∈ partX w) (ht : s 0 = 0) :
    -wnorm1 w ≤ wz w s := by
  obtain ⟨_, _, hbox, _⟩ := hs
  unfold wz wnorm1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hb : |s i.succ| ≤ 1 := by have := hbox i; rw [ht] at this; linarith
  have h1 : |(w i : ℝ) * s i.succ| ≤ |(w i : ℝ)| := by
    rw [abs_mul]; nlinarith [abs_nonneg (w i : ℝ), abs_nonneg (s i.succ)]
  have := neg_abs_le ((w i : ℝ) * s i.succ)
  linarith

lemma wz_int {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ)
    (h : ∀ i : Fin d, s i.succ = 1 ∨ s i.succ = -1) : ∃ n : ℤ, wz w s = n := by
  classical
  refine ⟨∑ i, w i * (if s i.succ = 1 then 1 else -1), ?_⟩
  unfold wz
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with h1 | h1
  · simp [h1]
  · have : s i.succ ≠ 1 := by rw [h1]; norm_num
    rw [if_neg this, h1]

theorem lemma_3_4' {d : ℕ} (w : Fin d → ℤ) (s s' : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) (hs' : s' ∈ Set.extremePoints ℝ (partX w))
    (hu : partUtilde w s' < partUtilde w s) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    partU w s' y < partU w s y := by
  have hW := wnorm1_nonneg w
  set W := wnorm1 w with hWdef
  set c : ℝ := y / (3 * (1 + W)) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hcy : 3 * c * (1 + W) = y := by
    rw [hcdef]; field_simp
  have key : ∀ v, partU w v y = partUtilde w v + c * (1 - wz w v - 2 * v 0) := by
    intro v; rfl
  rw [key, key]
  unfold partUtilde at hu ⊢
  rcases partX_vertex_t w s hs with hb | h0 <;>
    rcases partX_vertex_t w s' hs' with hb' | h0'
  · subst hb; subst hb'; exact absurd hu (lt_irrefl _)
  · -- s = ⊥, s' has t = 0
    subst hb
    rw [wz_bot] at hu ⊢
    simp only [Pi.single_eq_same] at hu ⊢
    rw [h0'] at hu ⊢
    have hlt : wz w s' < 1 := by linarith
    obtain ⟨n, hn⟩ := wz_int w s' (partX_vertex_pm1 w s' hs' h0' hlt)
    have hn1 : (n : ℝ) ≤ -1 := by
      have : (n : ℝ) < 0 := by rw [← hn]; linarith
      have : n < 0 := by exact_mod_cast this
      have : n ≤ -1 := by omega
      exact_mod_cast this
    have hge := wz_ge w s' hs'.1 h0'
    set k : ℝ := -wz w s' with hk
    have hk1 : 1 ≤ k := by rw [hk, hn]; linarith
    have hkW : k ≤ W := by rw [hk]; linarith
    have hc1 : 3 * c * (1 + k) < 1 := by
      have : 3 * c * (1 + k) ≤ 3 * c * (1 + W) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      linarith
    have hc2 : 6 * c < 1 := by nlinarith
    have : wz w s' = -k := by rw [hk]; ring
    rw [this]
    nlinarith
  · -- s has t = 0, s' = ⊥
    subst hb'
    rw [wz_bot] at hu ⊢
    simp only [Pi.single_eq_same] at hu ⊢
    rw [h0] at hu ⊢
    have h1 : wz w s ≤ 1 := by have := hs.1.2.2.2; rw [h0] at this; linarith
    nlinarith
  · rw [h0, h0'] at hu ⊢
    have hc1 : c < 1 := by
      have : 3 * c ≤ 3 * c * (1 + W) := by nlinarith
      linarith
    nlinarith

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {d : ℕ} (w : Fin d → ℤ) (s s' : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) (hs' : s' ∈ Set.extremePoints ℝ (partX w))
    (hu : partUtilde w s' < partUtilde w s) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    partU w s' y < partU w s y :=
  ProperEqExtensive.Sec3.lemma_3_4' w s s' hs hs' hu y hy0 hy1
