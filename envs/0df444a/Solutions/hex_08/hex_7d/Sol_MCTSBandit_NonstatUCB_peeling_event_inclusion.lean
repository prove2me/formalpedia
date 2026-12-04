-- Prove2me | solution 1 for MCTSBandit.NonstatUCB.peeling_event_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:32:17.826478+00:00
-- url     : https://prove2.me/submissions/5535c4f6-ed97-4485-acee-970c6fdd7545

import Definitions.hex_a8.hex_cd.Def_MCTSBandit_NonstatUCB_UCB

open MCTSBandit.NonstatUCB

namespace MCTSAux

universe u

theorem pc_zero {Ω : Type u} {K : ℕ} (I : ℕ → Ω → Fin K) (j : Fin K) (ω : Ω) :
    pullCount I j 0 ω = 0 := by
  unfold pullCount
  simp

theorem pc_succ {Ω : Type u} {K : ℕ} (I : ℕ → Ω → Fin K) (j : Fin K) (t : ℕ) (ω : Ω) :
    pullCount I j (t + 1) ω = pullCount I j t ω + (if I (t + 1) ω = j then 1 else 0) := by
  unfold pullCount
  have h : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : t + 1 ∉ (Finset.Icc 1 t).filter (fun l => I l ω = j) := by
    intro hh
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2
    omega
  rw [h, Finset.filter_insert]
  split_ifs with hc
  · first | rw [Finset.card_insert_of_notMem hn] | rw [Finset.card_insert_of_not_mem hn]
  · rfl

theorem pc_pair {Ω : Type u} {K : ℕ} (I : ℕ → Ω → Fin K) (i j : Fin K) (hij : i ≠ j) (ω : Ω) :
    ∀ t : ℕ, pullCount I i t ω + pullCount I j t ω ≤ t := by
  intro t
  induction t with
  | zero => rw [pc_zero, pc_zero]
  | succ t ih =>
    rw [pc_succ, pc_succ]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    · omega
    · omega
    · omega

theorem first_exceed {Ω : Type u} {K : ℕ} (I : ℕ → Ω → Fin K) (i : Fin K) (ω : Ω) (u : ℕ) :
    ∀ n : ℕ, u < pullCount I i n ω →
      ∃ t, 1 ≤ t ∧ t ≤ n ∧ I t ω = i ∧ pullCount I i (t - 1) ω = u := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [pc_zero] at h
    omega
  | succ n ih =>
    intro h
    by_cases h' : u < pullCount I i n ω
    · obtain ⟨t, h1, h2, h3, h4⟩ := ih h'
      exact ⟨t, h1, by omega, h3, h4⟩
    · rw [pc_succ] at h
      split_ifs at h with hc
      · refine ⟨n + 1, by omega, le_rfl, hc, ?_⟩
        rw [Nat.add_sub_cancel]
        omega
      · omega

theorem bonus_mono (β ξ α η : ℝ) (hβ : 0 < β) (hξ : 0 < ξ) (hα : 0 ≤ α) (t t' s : ℕ)
    (h : t ≤ t') : bonus β ξ α η t s ≤ bonus β ξ α η t' s := by
  unfold bonus
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg s) _)
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hβ.le _)
  exact Real.rpow_le_rpow (Nat.cast_nonneg t) (by exact_mod_cast h) (div_nonneg hα hξ.le)

end MCTSAux

universe u

theorem solution {Ω : Type u} {K : ℕ}
    (X : Fin K → ℕ → Ω → ℝ) (I : ℕ → Ω → Fin K)
    (μ : Fin K → ℝ) (istar i : Fin K) (β ξ η α Δ : ℝ)
    (hβ : 1 < β) (hξ : 0 < ξ)
    (hη0 : (1 / 2 : ℝ) ≤ η) (hη1 : η < 1)
    (hα0 : ξ * η * (1 - η) ≤ α) (hα1 : α < ξ * (1 - η))
    (hα2 : 2 < α) (hgap : GapLB μ istar Δ)
    (hI : IsUCBRun X β ξ α η I) (hi : i ≠ istar)
    (n u : ℕ) (hu : Afun Δ β ξ α η n ≤ u) (τ : ℝ) (ω : Ω)
    (hE1 : ∀ t ∈ Finset.Icc u n, ucb X β ξ α η i u t ω ≤ τ)
    (hE2 : ∀ s ∈ Finset.Icc 1 (n - u), τ < ucb X β ξ α η istar s (u + s) ω) :
    pullCount I i n ω ≤ u := by
  by_contra hcon
  obtain ⟨t, ht1, htn, hIt, hcnt⟩ := MCTSAux.first_exceed I i ω u n (not_le.mp hcon)
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hcnt
  have hβ0 : 0 < β := by linarith
  have hu1 : 1 ≤ u := by
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpos : 0 < Afun Δ β ξ α η n := by
      unfold Afun
      exact Nat.ceil_pos.mpr (mul_pos (Real.rpow_pos_of_pos (mul_pos (div_pos two_pos hgap.1)
        (Real.rpow_pos_of_pos hβ0 _)) _) (Real.rpow_pos_of_pos hn _))
    omega
  have hpair := MCTSAux.pc_pair I i istar hi ω m
  obtain ⟨hA, hB⟩ := hI ω (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at hA hB
  by_cases hz : ∃ j : Fin K, pullCount I j m ω = 0
  · have := hA hz
    rw [hIt, hcnt] at this
    omega
  · push_neg at hz
    have h1 := hB hz istar
    rw [hIt, hcnt] at h1
    obtain ⟨s, hs⟩ : ∃ s, s = pullCount I istar m ω := ⟨_, rfl⟩
    rw [← hs] at h1
    have hs1 : 1 ≤ s := by
      have := hz istar
      omega
    have hsm : u + s ≤ m := by
      rw [hs, ← hcnt]
      exact hpair
    have h2 := hE2 s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
    have h3 := hE1 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h4 := MCTSAux.bonus_mono β ξ α η hβ0 hξ (by linarith) (u + s) m s hsm
    unfold ucb at h1 h2 h3
    linarith
