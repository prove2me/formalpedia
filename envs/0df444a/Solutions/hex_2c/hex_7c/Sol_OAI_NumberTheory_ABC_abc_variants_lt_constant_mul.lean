-- Prove2me | solution 1 for OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T15:14:49.924395+00:00
-- url     : https://prove2.me/submissions/e0af0620-fc5c-402f-8497-ce343df1b534
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_bf.hex_e6.Def_ABCRadical
import Theorems.hex_3a.hex_80.Thm_OAI_NumberTheory_ABC_Effective_explicit_abc_bound

open OAI.NumberTheory.ABC in
theorem solution (ε : ℝ) (hε : 0 < ε) : ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε) := by
  refine ⟨(Effective.cutoff ε : ℝ) + 1, ?_⟩
  intro a b c ha hb hc hcop hadd
  have hab : Nat.Coprime a b := by
    by_cases h : a = b
    · subst h
      have hac : Nat.Coprime a c := hcop (by simp) (by simp) (by omega)
      have : a = 1 := by
        have := Nat.Coprime.eq_one_of_dvd hac (show a ∣ c from ⟨2, by omega⟩)
        exact this
      subst this
      exact Nat.coprime_one_left _
    · exact hcop (by simp) (by simp) h
  have h1 := Effective.explicit_abc_bound ε hε a b c ha hb hadd hab
  have hrad : 0 < (radical (a * b * c) : ℝ) := by
    have : 0 < radical (a * b * c) := by
      unfold radical
      exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    exact_mod_cast this
  have hpos : 0 < (radical (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hrad _
  nlinarith
