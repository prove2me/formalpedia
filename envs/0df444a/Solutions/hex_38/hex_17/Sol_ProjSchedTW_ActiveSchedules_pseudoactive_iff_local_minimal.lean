-- Prove2me | solution 1 for ProjSchedTW.ActiveSchedules.pseudoactive_iff_local_minimal
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:37:50.976759+00:00
-- url     : https://prove2.me/submissions/397d7128-0554-496a-8634-51f317c31bda

import Mathlib
import Definitions.hex_3d.hex_a9.Def_ProjSchedTW_ActiveSchedules_Project
import Definitions.hex_11.hex_98.Def_ProjSchedTW_ActiveSchedules_Shifts
set_option autoImplicit false
namespace ProjSchedTW.ActiveSchedules

lemma convex_feasible {n : ℕ} {K : Type} (P : Project n K) (S S' : Fin (n + 2) → ℝ)
    (hS : S ∈ feasibleSet P) (hS' : S' ∈ feasibleSet P)
    (hO : scheduleOrder P S ⊆ scheduleOrder P S') (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a • S + b • S' ∈ feasibleSet P := by
  obtain ⟨⟨hT0, hTn, hTa⟩, hR0, hRn, hRu⟩ := hS
  obtain ⟨⟨hT0', hTn', hTa'⟩, hR0', hRn', hRu'⟩ := hS'
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hT0, hT0']
  · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hTn i, hTn' i]
  · intro e he
    have h1 := hTa e he
    have h2 := hTa' e he
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd : (P.δ e.1 e.2 : ℝ) = a * P.δ e.1 e.2 + b * P.δ e.1 e.2 := by
      rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · simp [hT0, hT0']
  · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hTn i, hTn' i]
  · intro k t ht
    set T := a • S + b • S' with hT
    classical
    by_cases hne : (activeSet P T t).Nonempty
    · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ S hne
      have key : activeSet P T t ⊆ activeSet P S (S i0) := by
        intro j hj
        have hj' := hj
        have hi0' := hi0
        simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj' hi0' ⊢
        refine ⟨hmax j hj, ?_⟩
        by_contra hcon
        push_neg at hcon
        by_cases hji : j = i0
        · subst hji
          have : T j = a * S j + b * S' j := rfl
          have hp : (0:ℝ) ≤ P.p j := Nat.cast_nonneg _
          have := hj'.1; have := hj'.2
          linarith
        · have hmem : (j, i0) ∈ scheduleOrder P S := ⟨hji, hcon⟩
          have h2 := hO hmem
          have h2' : S' j + (P.p j : ℝ) ≤ S' i0 := h2.2
          have h3 : T i0 = a * S i0 + b * S' i0 := rfl
          have h4 : T j = a * S j + b * S' j := rfl
          have h5 := hi0'.1
          have h6 := hj'.2
          nlinarith
      have hsub : usage P T k t ≤ usage P S k (S i0) := by
        unfold usage
        exact Finset.sum_le_sum_of_subset key
      exact hsub.trans (hRu k _ (hRn i0))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : usage P T k t = 0 := by simp [usage, hne]
      omega

lemma coord_lt {n : ℕ} (S S' : Fin (n + 2) → ℝ) (ε : ℝ)
    (h : Real.sqrt (∑ i, (S' i - S i) ^ 2) < ε) (i : Fin (n + 2)) : |S' i - S i| < ε := by
  have h1 : (S' i - S i) ^ 2 ≤ ∑ i, (S' i - S i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (S' i - S i) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq_eq_abs] at this
  linarith

lemma gap_exists {n : ℕ} {K : Type} (P : Project n K) (S : Fin (n + 2) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, S j < S i + (P.p i : ℝ) → ε ≤ S i + (P.p i : ℝ) - S j := by
  classical
  by_cases hne : (Finset.univ.filter (fun e : Fin (n + 2) × Fin (n + 2) =>
      S e.2 < S e.1 + (P.p e.1 : ℝ))).Nonempty
  · obtain ⟨e0, he0, hmin⟩ := Finset.exists_min_image _
      (fun e : Fin (n + 2) × Fin (n + 2) => S e.1 + (P.p e.1 : ℝ) - S e.2) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he0 hmin
    refine ⟨S e0.1 + (P.p e0.1 : ℝ) - S e0.2, by linarith, fun i j h => ?_⟩
    exact hmin (i, j) h
  · refine ⟨1, one_pos, fun i j h => ?_⟩
    exact absurd ⟨(i, j), by simpa using h⟩ hne

lemma main {n : ℕ} {K : Type} (P : Project n K) (S : Fin (n + 2) → ℝ) :
    IsPseudoactive P S ↔
      ∃ ε : ℝ, 0 < ε ∧
        Minimal (· ∈ feasibleSet P ∩ {S' | Real.sqrt (∑ i, (S' i - S i) ^ 2) < ε}) S := by
  constructor
  · rintro ⟨hS, hn⟩
    obtain ⟨ε, hε, hgap⟩ := gap_exists P S
    refine ⟨ε, hε, ⟨⟨hS, ?_⟩, ?_⟩⟩
    · simp [hε]
    · rintro S' ⟨hS', hb⟩ hle
      by_contra hnle
      have hne : S' ≠ S := by
        intro h; apply hnle; rw [h]
      apply hn
      refine ⟨S', ⟨⟨hS, hS', hne⟩, Or.inr ?_⟩, hle, hne⟩
      rintro ⟨i, j⟩ ⟨hij, hs⟩
      refine ⟨hij, ?_⟩
      by_contra hc
      push_neg at hc
      have g := hgap i j hc
      have c := coord_lt S S' ε hb i
      have := abs_lt.mp c
      have hj : S' j ≤ S j := hle j
      simp only at hs
      linarith [this.1]
  · rintro ⟨ε, hε, ⟨hS, hmin⟩⟩
    refine ⟨hS.1, ?_⟩
    rintro ⟨S', ⟨hg, hmono⟩, hle, hne⟩
    obtain ⟨_, hS', _⟩ := hg
    set D := Real.sqrt (∑ i, (S' i - S i) ^ 2) with hD
    have hD0 : 0 ≤ D := Real.sqrt_nonneg _
    set τ := ε / (D + ε) with hτ
    have hτ0 : 0 < τ := div_pos hε (by linarith)
    have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one (by linarith)]; linarith
    have hfeas : S + τ • (S' - S) ∈ feasibleSet P := by
      rcases hmono with hO | hO
      · have := convex_feasible P S S' hS.1 hS' hO (1 - τ) τ (by linarith) hτ0.le (by ring)
        convert this using 1
        ext i; simp; ring
      · have := convex_feasible P S' S hS' hS.1 hO τ (1 - τ) hτ0.le (by linarith) (by ring)
        convert this using 1
        ext i; simp; ring
    have hnorm : Real.sqrt (∑ i, ((S + τ • (S' - S)) i - S i) ^ 2) < ε := by
      have : ∑ i, ((S + τ • (S' - S)) i - S i) ^ 2 = τ ^ 2 * ∑ i, (S' i - S i) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        simp; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ0.le, ← hD]
      have : τ * D < ε := by
        rw [hτ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      exact this
    have hle2 : S + τ • (S' - S) ≤ S := by
      intro i
      have := hle i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      nlinarith
    have := hmin ⟨hfeas, hnorm⟩ hle2
    apply hne
    funext i
    have h1 := this i
    have h2 := hle i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1
    have : τ * (S' i - S i) ≥ 0 := by nlinarith
    have : S' i - S i = 0 := by
      by_contra hh
      have : S' i - S i < 0 := lt_of_le_of_ne (by linarith) hh
      nlinarith
    linarith

end ProjSchedTW.ActiveSchedules

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.ActiveSchedules.Project n K)
    (S : Fin (n + 2) → ℝ) :
    ProjSchedTW.ActiveSchedules.IsPseudoactive P S ↔
      ∃ ε : ℝ, 0 < ε ∧
        Minimal (· ∈ ProjSchedTW.ActiveSchedules.feasibleSet P ∩
          {S' | Real.sqrt (∑ i, (S' i - S i) ^ 2) < ε}) S :=
  ProjSchedTW.ActiveSchedules.main P S
