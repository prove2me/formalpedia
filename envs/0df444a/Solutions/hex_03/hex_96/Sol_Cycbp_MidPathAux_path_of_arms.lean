-- Prove2me | solution 1 for Cycbp.MidPathAux.path_of_arms
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:46:09.009656+00:00
-- url     : https://prove2.me/submissions/1139126a-e88c-4f31-8ce9-df83fe82e998

import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_02.hex_ee.Thm_Cycbp_MidPathAux_adj_arm

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

namespace Blk

end Blk

end Cycbp

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

theorem adj_pos {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) {p q : ℕ}
    (hpq : q = p + 1 ∨ p = q + 1 ∨ q = p + b ∨ p = q + b)
    (hpL : p ≤ L) (hqL : q ≤ L) (harm : (p ≤ c ∧ q ≤ c) ∨ (c + 1 ≤ p ∧ c + 1 ≤ q)) :
    (proc k G 1).Adj (u p) (u q) := by
  rcases hpq with h | h | h | h
  · subst h; exact adj_arm hk hb hf (Or.inl rfl) (by omega) (by omega)
  · subst h; exact (adj_arm hk hb hf (Or.inl rfl) (by omega) (by omega)).symm
  · subst h; exact adj_arm hk hb hf (Or.inr rfl) (by omega) (by omega)
  · subst h; exact (adj_arm hk hb hf (Or.inr rfl) (by omega) (by omega)).symm

end MidPathAux

end Cycbp

namespace Cycbp.MidPathAux
end Cycbp.MidPathAux
open Cycbp Cycbp.MidPathAux
universe u
variable {V : Type u} {G : SimpleGraph V}

theorem solution {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    (A B : ℕ → ℕ) (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (hA0 : A 0 = 0) (hAn : A (n - 1) = c) (hB0 : B 0 = 0) (hBn : B (n' - 1) = L - 1 - c)
    (hAle : ∀ i, i < n → A i ≤ c) (hBle : ∀ j, j < n' → B j ≤ L - 1 - c)
    (hAst : ∀ i, i + 1 < n → A (i + 1) = A i + 1 ∨ A i = A (i + 1) + 1 ∨
      A (i + 1) = A i + b ∨ A i = A (i + 1) + b)
    (hBst : ∀ j, j + 1 < n' → B (j + 1) = B j + 1 ∨ B j = B (j + 1) + 1 ∨
      B (j + 1) = B j + b ∨ B j = B (j + 1) + b)
    (hAinj : ∀ i j, i < n → j < n → A i = A j → i = j)
    (hBinj : ∀ i j, i < n' → j < n' → B i = B j → i = j)
    (hAB : ∀ i j, i < n → j < n' → A i = B j → A i = 0 ∨ A i = c) :
    IsPathFn (proc k G 1) (n + n') (fun i => u (armPos n c A B i)) (u 0) (u L) := by
  have hposL : ∀ i, i < n + n' → armPos n c A B i ≤ L := by
    intro i hi
    simp only [armPos]
    split_ifs with h
    · omega
    · have := hBle (i - n) (by omega); omega
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · show u (armPos n c A B 0) = u 0
    simp only [armPos, if_pos hn, Nat.sub_zero, hAn, Nat.sub_self]
  · show u (armPos n c A B (n + n' - 1)) = u L
    simp only [armPos]
    rw [if_neg (by omega), show n + n' - 1 - n = n' - 1 by omega, hBn]
    congr 1; omega
  · intro i hi
    show (proc k G 1).Adj (u (armPos n c A B i)) (u (armPos n c A B (i + 1)))
    simp only [armPos]
    by_cases h1 : i + 1 < n
    · rw [if_pos (by omega : i < n), if_pos h1]
      have e : n - 1 - i = (n - 1 - (i + 1)) + 1 := by omega
      rw [e]
      have hs := hAst (n - 1 - (i + 1)) (by omega)
      have b1 := hAle (n - 1 - (i + 1)) (by omega)
      have b2 := hAle (n - 1 - (i + 1) + 1) (by omega)
      apply adj_pos hk hb hf <;> omega
    · by_cases h2 : i < n
      · rw [if_pos h2, if_neg h1, show n - 1 - i = 0 by omega, show i + 1 - n = 0 by omega,
          hA0, hB0]
        simpa using le_proc k G 1 (hf.walk c hcL)
      · rw [if_neg h2, if_neg h1]
        have e : i + 1 - n = (i - n) + 1 := by omega
        rw [e]
        have hs := hBst (i - n) (by omega)
        have b1 := hBle (i - n) (by omega)
        have b2 := hBle (i - n + 1) (by omega)
        apply adj_pos hk hb hf <;> omega
  · have posinj : ∀ i j, i < n + n' → j < n + n' →
        armPos n c A B i = armPos n c A B j → i = j := by
      intro i j hi hj e
      simp only [armPos] at e
      split_ifs at e with h1 h2 h2
      · have := hAle (n - 1 - i) (by omega)
        have := hAle (n - 1 - j) (by omega)
        have := hAinj (n - 1 - i) (n - 1 - j) (by omega) (by omega) (by omega)
        omega
      · have := hAle (n - 1 - i) (by omega); omega
      · have := hAle (n - 1 - j) (by omega); omega
      · have := hBinj (i - n) (j - n) (by omega) (by omega) (by omega)
        omega
    have key : ∀ i j, i < n + n' → j < n + n' → armPos n c A B i < armPos n c A B j →
        u (armPos n c A B i) ≠ u (armPos n c A B j) := by
      intro i j hi hj hlt e
      have hsum := hf.sym _ _ hlt (hposL j hj) e
      simp only [armPos] at hlt hsum e
      split_ifs at hlt hsum e with h1 h2 h2
      · have := hAle (n - 1 - i) (by omega)
        have := hAle (n - 1 - j) (by omega)
        omega
      · have hx := hAle (n - 1 - i) (by omega)
        have hy := hBle (j - n) (by omega)
        have hxy : A (n - 1 - i) = B (j - n) := by omega
        rcases hAB _ _ (by omega) (by omega) hxy with h0 | h0
        · rw [← hxy, h0] at e
          exact (hf.walk c hcL).ne (by simpa using e)
        · rw [← hxy, h0, Nat.sub_self, show c + 1 + c = L by omega] at e
          exact hne e
      · have := hAle (n - 1 - j) (by omega); omega
      · omega
    intro i j hi hj e
    by_contra hij
    have hp : armPos n c A B i ≠ armPos n c A B j := fun h => hij (posinj i j hi hj h)
    rcases Nat.lt_or_gt_of_ne hp with h | h
    · exact key i j hi hj h e
    · exact key j i hj hi h e.symm
