-- Prove2me | solution 1 for StationaryBwK.eq_10_11
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:51:16.628687+00:00
-- url     : https://prove2.me/submissions/018fb6a3-c0d5-443c-bb9c-ad704a88e6a4

import Mathlib
import Definitions.hex_f0.hex_41.Def_StationaryBwK_Benchmark
import Definitions.hex_9b.hex_4b.Def_StationaryBwK_Play

open StationaryBwK

theorem solution {Ω : Type*} {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B) (hBT : B ≤ T)
    (R : ℕ → Ω → Fin K → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ) (A : ℕ → Ω → Fin K)
    (I : ℕ → Ω → Option (Fin d)) (r : ℕ → Fin K → Ω → ℝ) (c : ℕ → Fin d → Fin K → Ω → ℝ)
    (ω : Ω) (ε : ℝ) (p : Fin K → ℝ) (hp : p ∈ stdSimplex ℝ (Fin K))
    (hpc : ∀ t ∈ Finset.Icc 1 T, ∀ i, expect p (fun a => c t i a ω) ≤ rho T B)
    (hr : ∀ t ∈ Finset.Icc 1 T, ∀ a, r t a ω ≤ 1)
    (hZ : ∀ a : Fin K,
      -ε ≤ zProc (rho T B) R C r c I (stopTime T B C A ω) a ω - zProc (rho T B) R C r c I 0 a ω) :
    ∑ t ∈ Finset.Icc 1 T, expect p (fun a => r t a ω) -
        ((T : ℝ) - (stopTime T B C A ω : ℝ)) - ε ≤
      ⨆ a : Fin K, ∑ t ∈ Finset.Icc 1 (stopTime T B C A ω), lagr (rho T B) R C t ω a (I t ω) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hρpos : 0 < rho T B := by rw [rho]; exact div_pos hB hTpos
  have hτT : stopTime T B C A ω ≤ T := by
    unfold stopTime
    exact Finset.sup_le (fun t ht => (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2)
  generalize stopTime T B C A ω = τ at hZ hτT ⊢
  generalize rho T B = ρ at hZ hpc hρpos ⊢
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Fin K → ℝ, g = fun t a =>
      match I t ω with
      | none => 0
      | some i => (1 / ρ) * (ρ - c t i a ω) := ⟨_, rfl⟩
  have hZ' : ∀ a, -ε ≤ zProc ρ R C r c I τ a ω := by
    intro a
    have z0 : zProc ρ R C r c I 0 a ω = 0 := by simp [zProc]
    have := hZ a
    rw [z0] at this
    linarith
  have hL : ∀ a, ∑ t ∈ Finset.Icc 1 τ, lagr ρ R C t ω a (I t ω) =
      zProc ρ R C r c I τ a ω + ∑ t ∈ Finset.Icc 1 τ, r t a ω + ∑ t ∈ Finset.Icc 1 τ, g t a := by
    intro a
    unfold zProc
    rw [hg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [lagr]
    rcases hI : I t ω with _ | i <;> simp only [penalty] <;> ring
  have h3 : ∀ t ∈ Finset.Icc 1 τ, 0 ≤ ∑ a, p a * g t a := by
    intro t ht
    have htT : t ∈ Finset.Icc 1 T := by
      have := Finset.mem_Icc.mp ht
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    rw [hg]
    simp only
    rcases hI : I t ω with _ | i
    · simp
    · simp only
      have e : ∀ a, p a * (1 / ρ * (ρ - c t i a ω)) = (1 / ρ) * (ρ * p a - p a * c t i a ω) :=
        fun a => by ring
      simp only [e]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1]
      have := hpc t htT i
      unfold expect at this
      exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨S, hS⟩ : ∃ S, S = ⨆ a : Fin K, ∑ t ∈ Finset.Icc 1 τ, lagr ρ R C t ω a (I t ω) :=
    ⟨_, rfl⟩
  rw [← hS]
  have hsup : ∀ a, ∑ t ∈ Finset.Icc 1 τ, lagr ρ R C t ω a (I t ω) ≤ S := by
    intro a
    rw [hS]
    exact le_ciSup (Set.finite_range
      (fun a : Fin K => ∑ t ∈ Finset.Icc 1 τ, lagr ρ R C t ω a (I t ω))).bddAbove a
  have h1 : ∑ a, p a * ∑ t ∈ Finset.Icc 1 τ, lagr ρ R C t ω a (I t ω) ≤ S := by
    calc ∑ a, p a * ∑ t ∈ Finset.Icc 1 τ, lagr ρ R C t ω a (I t ω)
        ≤ ∑ a, p a * S :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hsup a) (hp0 a))
      _ = S := by rw [← Finset.sum_mul, hp1, one_mul]
  have h2 : ∑ a, p a * (∑ t ∈ Finset.Icc 1 τ, r t a ω + ∑ t ∈ Finset.Icc 1 τ, g t a - ε) ≤
      ∑ a, p a * ∑ t ∈ Finset.Icc 1 τ, lagr ρ R C t ω a (I t ω) := by
    refine Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left ?_ (hp0 a))
    rw [hL a]
    linarith [hZ' a]
  have hA : ∑ a, p a * ∑ t ∈ Finset.Icc 1 τ, r t a ω =
      ∑ t ∈ Finset.Icc 1 τ, expect p (fun a => r t a ω) := by
    simp only [expect, Finset.mul_sum]
    exact Finset.sum_comm
  have hB' : ∑ a, p a * ∑ t ∈ Finset.Icc 1 τ, g t a =
      ∑ t ∈ Finset.Icc 1 τ, ∑ a, p a * g t a := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have h4 : ∑ a, p a * (∑ t ∈ Finset.Icc 1 τ, r t a ω + ∑ t ∈ Finset.Icc 1 τ, g t a - ε) =
      ∑ t ∈ Finset.Icc 1 τ, expect p (fun a => r t a ω) +
        ∑ t ∈ Finset.Icc 1 τ, ∑ a, p a * g t a - ε := by
    have e : ∀ a, p a * (∑ t ∈ Finset.Icc 1 τ, r t a ω + ∑ t ∈ Finset.Icc 1 τ, g t a - ε) =
        p a * ∑ t ∈ Finset.Icc 1 τ, r t a ω + p a * ∑ t ∈ Finset.Icc 1 τ, g t a - p a * ε :=
      fun a => by ring
    simp only [e]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB', ← Finset.sum_mul, hp1, one_mul]
  have h5 : 0 ≤ ∑ t ∈ Finset.Icc 1 τ, ∑ a, p a * g t a := Finset.sum_nonneg h3
  have h6 : ∑ t ∈ Finset.Icc 1 T, expect p (fun a => r t a ω) - ((T : ℝ) - τ) ≤
      ∑ t ∈ Finset.Icc 1 τ, expect p (fun a => r t a ω) := by
    have hsub : Finset.Icc 1 τ ⊆ Finset.Icc 1 T := Finset.Icc_subset_Icc le_rfl hτT
    have hsd := Finset.sum_sdiff hsub (f := fun t => expect p (fun a => r t a ω))
    have hle : ∑ t ∈ Finset.Icc 1 T \ Finset.Icc 1 τ, expect p (fun a => r t a ω) ≤
        (Finset.Icc 1 T \ Finset.Icc 1 τ).card • (1 : ℝ) := by
      refine Finset.sum_le_card_nsmul _ _ _ (fun t ht => ?_)
      have htT : t ∈ Finset.Icc 1 T := (Finset.mem_sdiff.mp ht).1
      unfold expect
      rw [← hp1]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have := mul_le_mul_of_nonneg_left (hr t htT a) (hp0 a)
      linarith
    have hcard : ((Finset.Icc 1 T \ Finset.Icc 1 τ).card : ℝ) = (T : ℝ) - τ := by
      have hc : (Finset.Icc 1 T \ Finset.Icc 1 τ).card = T - τ := by
        first
          | rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]
          | rw [Finset.card_sdiff hsub, Nat.card_Icc, Nat.card_Icc]
        omega
      rw [hc, Nat.cast_sub hτT]
    rw [nsmul_eq_mul, mul_one, hcard] at hle
    linarith
  linarith
