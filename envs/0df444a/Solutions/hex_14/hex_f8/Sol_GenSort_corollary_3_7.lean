-- Prove2me | solution 1 for GenSort.corollary_3_7
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:05:38.566306+00:00
-- url     : https://prove2.me/submissions/b4fda4d4-d887-46f7-8231-8c75224f809f

import Theorems.hex_ed.hex_62.Thm_GenSort_lemma_3_5
import Mathlib
import Definitions.hex_d5.hex_54.Def_GenSort_badEdges
import Definitions.hex_76.hex_93.Def_GenSort_score
import Definitions.hex_ba.hex_86.Def_GenSort_IsTopSelection
import Definitions.hex_80.hex_d9.Def_GenSort_removalSet
import Definitions.hex_29.hex_19.Def_GenSort_IsTrueOrder
import Definitions.hex_64.hex_c5.Def_GenSort_sampleExp
import Definitions.hex_b2.hex_3a.Def_GenSort_sPar
import Definitions.hex_b4.hex_ad.Def_GenSort_tPar
open GenSort
theorem solution {d : ℕ} {n : ℕ} {L R : Type*} [Fintype L] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (ℓ : L → Fin n) (r : R → Fin n) (π : Equiv.Perm (Fin n)) (hd : 0 < d) (hL : Fintype.card L ≤ 2 * n)
    (hw : 0 < (badEdges E ℓ r π).card)
    (τst : (Fin (sPar n d) → R) → Equiv.Perm (Fin (sPar n d)))
    (hτ : ∀ S, IsTrueOrder r π S (τst S)) (Q : (Fin (sPar n d) → R) → R → Finset L)
    (hQ : ∀ S, IsTopSelection E (score E S (τst S)) (tPar n d) (Q S)) :
    sampleExp (badEdges E ℓ r π) (sPar n d) (fun x =>
        ((badEdges (E \ removalSet E ℓ r π (fun i => (x i).2) (Q fun i => (x i).2)) ℓ r π).card :
          ℝ)) ≤
      (Fintype.card L : ℝ) * (badEdges E ℓ r π).card / ((sPar n d + 1) * tPar n d) ∧
    (Fintype.card L : ℝ) * (badEdges E ℓ r π).card / ((sPar n d + 1) * tPar n d) ≤
      ((badEdges E ℓ r π).card : ℝ) / 32 := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp hw
  have lt := (Finset.mem_filter.mp he).2
  have hn : 1 < n := by omega
  have log : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  have hn' : 0 < (n : ℝ) := by positivity
  have hd' : 0 < (d : ℝ) := by positivity
  have hs : 0 < sPar n d := Nat.ceil_pos.mpr (by positivity)
  have ht : 0 < tPar n d := Nat.ceil_pos.mpr (by positivity)
  refine ⟨lemma_3_5 E ℓ r π _ _ hs ht hw τst hτ Q hQ, ?_⟩
  have prod : 64 * (n : ℝ) ≤ ((sPar n d : ℝ) + 1) * tPar n d := by
    calc
      _ = ((2 : ℝ)^18 * n * Real.logb 2 n / d) * (d / (2^12 * Real.logb 2 n)) := by
        field_simp
        <;> ring
      _ ≤ _ := by
        apply mul_le_mul _ (Nat.le_ceil _) (by positivity) (by positivity)
        exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hL' : (Fintype.card L : ℝ) ≤ 2 * n := by exact_mod_cast hL
  have h : (Fintype.card L : ℝ) * 32 ≤ ((sPar n d : ℝ) + 1) * tPar n d := by linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (mul_comm _ _)
