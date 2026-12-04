-- Prove2me | solution 1 for KempeCloning.ham_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T16:04:42.045677+00:00
-- url     : https://prove2.me/submissions/db79a340-6925-4d8f-99b1-43a3156db7d3

import Definitions.hex_b3.hex_3c.Def_KempeCloning_ham
import Definitions.hex_2a.hex_53.Def_KempeCloning_cloneState
import Theorems.hex_bd.hex_2c.Thm_KempeCloning_ham_cloneState

open KempeCloning

theorem solution (γ : ℝ) (m N : ℕ) (Φ : FockVec)
    (hΦ : Φ ∈ Submodule.span ℂ (Set.range fun l : Fin (N + 1) => cloneState m N l)) :
    ham γ Φ ∈ Submodule.span ℂ (Set.range fun l : Fin (N + 1) => cloneState m N l) := by
  set S : Submodule ℂ FockVec :=
    Submodule.span ℂ (Set.range fun l : Fin (N + 1) => cloneState m N l)
  have hmem : ∀ k : ℕ, k ≤ N → cloneState m N k ∈ S := fun k hk =>
    Submodule.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
  have hrec := ham_cloneState γ m N
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨l, rfl⟩
    dsimp only
    by_cases hN : N = 0
    · subst hN
      have hl0 : l.val = 0 := by omega
      rw [hl0, hrec.2.2.2 rfl]
      exact S.zero_mem
    · have hN1 : 1 ≤ N := by omega
      by_cases hl0 : l.val = 0
      · rw [hl0, hrec.2.1 hN1]
        exact S.smul_mem _ (S.smul_mem _ (hmem 1 hN1))
      · by_cases hlN : l.val = N
        · rw [hlN, hrec.2.2.1 hN1]
          exact S.smul_mem _ (S.smul_mem _ (hmem (N - 1) (Nat.sub_le N 1)))
        · rw [hrec.1 l.val (by omega) (by omega)]
          exact S.smul_mem _
            (S.add_mem (S.smul_mem _ (hmem (l.val + 1) (by omega)))
              (S.smul_mem _ (hmem (l.val - 1) (by omega))))
  · rw [map_zero]
    exact S.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact S.add_mem hx hy
  · intro c x _ hx
    rw [map_smul]
    exact S.smul_mem c hx
