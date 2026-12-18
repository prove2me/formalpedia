-- Prove2me | solution 1 for AlgoMonoculture.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:49:58.741322+00:00
-- url     : https://prove2.me/submissions/2495d3d1-9512-4afc-8dd3-2d2a99c23ad1

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames
import Definitions.hex_0c.hex_45.Def_AlgoMonoculture_Strategies

open AlgoMonoculture TwoPlayerGame

theorem coord_expected {A : Type*} [Fintype A] [DecidableEq A] (i : Player) (σ τ : A → ℝ) :
    (coordinationGame A).expectedPayoff i σ τ = ∑ a, σ a * τ a := by
  simp [expectedPayoff, coordinationGame, mul_ite, Finset.sum_ite_eq]

theorem coord_own {A : Type*} [Fintype A] [DecidableEq A] (i : Player) (σ τ : A → ℝ) :
    (coordinationGame A).ownPayoff i σ τ = ∑ a, σ a * τ a := by
  cases i
  · exact coord_expected _ σ τ
  · show (coordinationGame A).expectedPayoff _ τ σ = _
    rw [coord_expected]; simp [mul_comm]

theorem uniform_mem {A : Type*} [Fintype A] (hn : 1 < Fintype.card A) :
    uniform A ∈ stdSimplex ℝ A := by
  have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 0 < Fintype.card A)
  refine ⟨fun a => ?_, ?_⟩
  · simp only [uniform]; positivity
  · simp [uniform, Finset.sum_const, Finset.card_univ]
    field_simp

theorem sum_uniform_mul {A : Type*} [Fintype A] (τ : A → ℝ) (hτ : τ ∈ stdSimplex ℝ A) :
    ∑ a, uniform A a * τ a = 1 / (Fintype.card A : ℝ) := by
  simp only [uniform, ← Finset.mul_sum, hτ.2, mul_one]

theorem exists_le_avg {A : Type*} [Fintype A] (hn : 1 < Fintype.card A) (σ : A → ℝ)
    (hσ : σ ∈ stdSimplex ℝ A) : ∃ a, σ a ≤ 1 / (Fintype.card A : ℝ) := by
  by_contra h
  push_neg at h
  have hne : (Finset.univ : Finset A).Nonempty := Finset.univ_nonempty_iff.2
    (Fintype.card_pos_iff.1 (by omega))
  have := Finset.sum_lt_sum_of_nonempty hne (fun a _ => h a)
  rw [hσ.2] at this
  simp [Finset.sum_const, Finset.card_univ] at this
  have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 0 < Fintype.card A)
  field_simp at this
  linarith

theorem point_mem {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    (fun b => if b = a then (1 : ℝ) else 0) ∈ stdSimplex ℝ A := by
  refine ⟨fun b => ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp

theorem solution {A : Type*} [Fintype A] [DecidableEq A] (hn : 1 < Fintype.card A)
    (i : Player) :
    uniform A ∈ stdSimplex ℝ A ∧
    (∀ τ ∈ stdSimplex ℝ A, (coordinationGame A).ownPayoff i (uniform A) τ = 1 / (Fintype.card A : ℝ)) ∧
    (∀ σ ∈ stdSimplex ℝ A, ∀ c : ℝ, (coordinationGame A).Guarantees i σ c →
      c ≤ 1 / (Fintype.card A : ℝ)) := by
  refine ⟨uniform_mem hn, fun τ hτ => ?_, fun σ hσ c hc => ?_⟩
  · rw [coord_own, sum_uniform_mul τ hτ]
  · obtain ⟨a, ha⟩ := exists_le_avg hn σ hσ
    have := hc _ (point_mem a)
    rw [coord_own] at this
    simp [mul_ite] at this
    linarith
