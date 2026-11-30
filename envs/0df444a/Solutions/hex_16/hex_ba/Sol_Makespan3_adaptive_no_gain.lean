-- Prove2me | solution 1 for Makespan3.adaptive_no_gain
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-29T15:53:24.808348+00:00
-- url     : https://prove2.me/submissions/d13b38ce-a5da-4613-8d09-d58db9ccaed2

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_9d.hex_e2.Thm_Makespan3_adaptive_two_job
import Theorems.hex_a3.hex_9d.Thm_Makespan3_adaptive_three_equal
import Theorems.hex_91.hex_94.Thm_Makespan3_adaptive_six_job
import Theorems.hex_fe.hex_2e.Thm_Makespan3_adaptive_eight_job
import Theorems.hex_0e.hex_c2.Thm_Makespan3_adaptive_phi
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

open Makespan3

namespace Makespan3.AdaptiveProof

section
variable (β : ℕ → ℝ → ℝ)

/-- Fractions of dispatches from index `k` on. -/
def Tail (k : ℕ) : Set ℝ := {y | ∃ j p, k ≤ j ∧ 0 < p ∧ β j p = y}

/-- `M k` is the largest fraction used from dispatch `k` on. -/
noncomputable def M (k : ℕ) : ℝ := sSup (Tail β k)

variable {β} (hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1)
include hβ

theorem tail_bdd (k : ℕ) : BddAbove (Tail β k) :=
  ⟨1, by rintro _ ⟨j, p, -, hp, rfl⟩; exact (hβ j p hp).2⟩

theorem le_M {k j : ℕ} {p : ℝ} (hj : k ≤ j) (hp : 0 < p) : β j p ≤ M β k :=
  le_csSup (tail_bdd hβ k) ⟨j, p, hj, hp, rfl⟩

theorem M_le {k : ℕ} {c : ℝ} (h : ∀ j p, k ≤ j → 0 < p → β j p ≤ c) : M β k ≤ c :=
  csSup_le ⟨β k 1, k, 1, le_rfl, one_pos, rfl⟩ (by rintro _ ⟨j, p, hj, hp, rfl⟩; exact h j p hj hp)

theorem M_anti {k k' : ℕ} (h : k ≤ k') : M β k' ≤ M β k :=
  M_le hβ (fun j p hj hp => le_M hβ (h.trans hj) hp)

end

theorem w_bounds {w : ℝ} (hw : RootW w) : 8037/10000 < w ∧ w < 8038/10000 := by
  unfold RootW at hw
  constructor
  · by_contra h; push Not at h
    nlinarith [sq_nonneg (w - 8037/10000), sq_nonneg w]
  · by_contra h; push Not at h
    nlinarith [sq_nonneg (w - 8038/10000), sq_nonneg w]

end Makespan3.AdaptiveProof

open Makespan3.AdaptiveProof in
theorem solution : Makespan3.AdaptiveNoGain := by
  intro w hw β hβ ρ hS
  obtain ⟨hw1, hw2⟩ := w_bounds hw
  have hH : w / (1 + w) < 44562/100000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  by_contra hρ
  push Not at hρ
  -- every fraction exceeds `t = 1 - w`
  have hlo : ∀ j p, 0 < p → 1 - w < β j p := by
    intro j p hp
    have h1 := adaptive_two_job β hβ ρ hS j p hp
    have hb1 := (hβ j p hp).2
    by_contra hc; push Not at hc
    have hd : 0 < 2 - β j p := by linarith
    have : w / (1 + w) ≤ (1 - β j p) / (2 - β j p) := by
      rw [div_le_div_iff₀ (by linarith) hd]; nlinarith
    linarith
  -- every fraction is at most `H - 1 - t < 0.2495`
  have hhi : ∀ j p, 0 < p → β j p ≤ 2495/10000 := by
    intro j p hp
    have := adaptive_three_equal β hβ ρ hS j p hp
    have := hlo (j + 1) p hp
    linarith
  -- three rounds of the six-job iteration
  have step6 : ∀ (k : ℕ) (c c' : ℝ), c ≤ 1/4 → (∀ j p, k ≤ j → 0 < p → β j p ≤ c) →
      (∀ y, 1 + 62500/203401 + y * (1 - 62500/203401) ≤
        ρ * (1 + max 0 (c * (1 + 62500/203401) - 62500/203401)) → y ≤ c') →
      ∀ j p, k + 4 ≤ j → 0 < p → β j p ≤ c' := by
    intro k c c' hc hk hy j p hj hp
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
    apply hy
    refine adaptive_six_job β hβ ρ hS c hc i (fun j' p' h1 h2 hp' => ⟨?_, hk j' p' ?_ hp'⟩) p hp
    · linarith [hlo j' p' hp']
    · omega
  have hρ' : ρ < 144562/100000 := by linarith
  have hρ0 : 0 < ρ := by
    have e1 := adaptive_three_equal β hβ ρ hS 0 1 one_pos
    have e2 := hlo 0 1 one_pos
    have e3 := hlo (0 + 1) 1 one_pos
    linarith
  have s1 := step6 0 (2495/10000) (2392/10000) (by norm_num) (fun j p _ hp => hhi j p hp)
    (by
      intro y hy
      rw [max_eq_right (by norm_num)] at hy
      nlinarith)
  have s2 := step6 4 (2392/10000) (2111/10000) (by norm_num) s1
    (by
      intro y hy
      rw [max_eq_right (by norm_num)] at hy
      nlinarith)
  have s3 := step6 8 (2111/10000) (1998/10000) (by norm_num) s2
    (by
      intro y hy
      rw [max_eq_left (by norm_num)] at hy
      nlinarith)
  -- the eight-job contraction from index 12 on
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 + w / (1 + w) - ρ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hMlo : ∀ k, 1 - w < M β k := fun k =>
    lt_of_lt_of_le (hlo k 1 one_pos) (le_M hβ le_rfl one_pos)
  have hM12 : M β 12 ≤ 1998/10000 := M_le hβ s3
  have contr : ∀ k, 12 ≤ k → M β (k + 4) ≤ M β k - δ := by
    intro k hk
    obtain ⟨m, hm⟩ : ∃ m, m = M β k := ⟨_, rfl⟩
    have hm1 : 1 - w ≤ m := by rw [hm]; exact (hMlo k).le
    have hm2 : m ≤ 201/1000 := by rw [hm]; linarith [M_anti hβ hk]
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = m * (1 + w) / (1 - m) := ⟨_, rfl⟩
    have hZ0 : 0 ≤ Z := by rw [hZ]; apply div_nonneg <;> nlinarith
    have hZ1 : Z ≤ 1/2 := by rw [hZ, div_le_iff₀ (by linarith)]; nlinarith
    obtain ⟨b, hb⟩ : ∃ b, b = (2*w - 1) / (2*w*(w*(1+w)) - Z) := ⟨_, rfl⟩
    have hden : 18/10 < 2*w*(w*(1+w)) - Z := by
      have h1 : (8037/10000)*(8037/10000) < w*w := by nlinarith
      have h2 : (8037/10000)*(8037/10000)*(18037/10000) < w*w*(1+w) := by nlinarith
      nlinarith
    have hb0 : 0 ≤ b := by rw [hb]; apply div_nonneg <;> linarith
    have hb1 : b < 1 := by rw [hb, div_lt_one (by linarith)]; linarith
    have hphi := adaptive_phi w hw m hm1 hm2
    rw [← hZ, ← hb] at hphi
    have hy : ∀ j p, k + 4 ≤ j → 0 < p →
        β j p ≤ (ρ - (3/2 + b * (1 - w*(1+w) + (1/2 - w) * Z))) / (1 - b) := by
      intro j p hj hp
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
      have h8 := adaptive_eight_job w hw β hβ ρ hS m hm1 hm2 i
        (fun j' p' _ _ hp' => (hlo j' p' hp').le)
        (fun j' p' h1 _ hp' => by rw [hm]; exact le_M hβ (by omega) hp') p hp
      rw [← hZ, ← hb] at h8
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hM4 := M_le hβ hy
    have hM4' := M_anti hβ (show k ≤ k + 4 by omega)
    rw [← hm] at hM4'
    rw [le_div_iff₀ (by linarith)] at hM4
    rw [← hm]
    have : (1 - b) * (m - M β (k + 4)) ≤ m - M β (k + 4) := by
      have := sub_nonneg.2 hM4'
      nlinarith
    nlinarith
  -- iterate the contraction until the fractions would fall below `t`
  have iter : ∀ j : ℕ, M β (12 + 4 * j) ≤ M β 12 - j * δ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := contr (12 + 4 * j) (by omega)
      rw [show 12 + 4 * (j + 1) = 12 + 4 * j + 4 by ring]
      push_cast
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / δ)
  have hjδ : 1 < j * δ := by rwa [div_lt_iff₀ hδ0] at hj
  have := iter j
  have := hMlo (12 + 4 * j)
  linarith
