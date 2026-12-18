-- Prove2me | solution 1 for AlgoMonoculture.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:49:55.736225+00:00
-- url     : https://prove2.me/submissions/de755f19-f296-4329-9510-b30112374987

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames
import Definitions.hex_c5.hex_fc.Def_AlgoMonoculture_AlgorithmicPlayer

open AlgoMonoculture TwoPlayerGame

theorem coord_expected {A : Type*} [Fintype A] [DecidableEq A] (i : Player) (σ τ : A → ℝ) :
    (coordinationGame A).expectedPayoff i σ τ = ∑ a, σ a * τ a := by
  simp [expectedPayoff, coordinationGame, mul_ite, Finset.sum_ite_eq]

theorem div_expected {A : Type*} [Fintype A] [DecidableEq A] (i : Player) (σ τ : A → ℝ) :
    (divergenceGame A).expectedPayoff i σ τ = (∑ a, σ a) * (∑ b, τ b) - ∑ a, σ a * τ a := by
  have h : ∀ a b : A, (if a = b then (0 : ℝ) else 1) = 1 - if a = b then 1 else 0 := by
    intro a b; split_ifs <;> norm_num
  simp only [expectedPayoff, divergenceGame, h, mul_sub, mul_one, Finset.sum_sub_distrib,
    Finset.sum_mul_sum, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem solution {A : Type*} [Fintype A] [DecidableEq A] (hn : 1 < Fintype.card A)
    {M M' : Type*} (P : AlgorithmicPlayer M A) (P' : AlgorithmicPlayer M' A) (m : M) (m' : M')
    (i : Player) :
    (coordinationGame A).expectedPayoff i (P.dist m) (P'.dist m') = P.agreementRate m P' m' ∧
    (divergenceGame A).expectedPayoff i (P.dist m) (P'.dist m') =
      1 - P.agreementRate m P' m' := by
  refine ⟨?_, ?_⟩
  · rw [coord_expected]; rfl
  · rw [div_expected, (P.dist_mem m).2, (P'.dist_mem m').2, one_mul]; rfl
