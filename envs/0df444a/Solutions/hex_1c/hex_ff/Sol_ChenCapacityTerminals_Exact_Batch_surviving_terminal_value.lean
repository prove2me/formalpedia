-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.surviving_terminal_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:16:43.622357+00:00
-- url     : https://prove2.me/submissions/bfdcb4bf-c4fa-4e61-ae13-4ca55ecbde79

import Theorems.hex_1a.hex_90.Thm_ChenCapacityTerminals_Exact_Batch_one_group_minimizer

set_option autoImplicit false

open ChenCapacityTerminals.Exact.Batch

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (U : ℝ) (hU : 0 < U)
    -- regions of the recursion: R 0 is the nonroot set, R (l+1) the minimizing region in R l
    (R : ℕ → Finset V) (J : ℕ → Finset V) (L : ℕ)
    (hsub : ∀ l < L, R (l + 1) ⊆ R l)
    (hmin : ∀ l < L, ∀ X : Finset V, X ⊆ R l →
      (arcs.sum fun e => if tl e ∉ R (l + 1) ∧ hd e ∈ R (l + 1) then c e else 0) -
          U * (J l ∩ R (l + 1)).card ≤
        (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) - U * (J l ∩ X).card)
    -- a terminal that survives every level
    (t : V) (ht : ∀ l < L, t ∈ J l ∧ t ∈ R (l + 1)) :
    -- every side of t in D can be replaced by a no more expensive side inside the final region
    ∀ S : Finset V, S ⊆ R 0 → t ∈ S →
      ∃ S' : Finset V, S' ⊆ R L ∧ t ∈ S' ∧
        (arcs.sum fun e => if tl e ∉ S' ∧ hd e ∈ S' then c e else 0) ≤
          arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0 := by
  induction L with
  | zero =>
    intro S hS htS
    exact ⟨S, hS, htS, le_refl _⟩
  | succ L ih =>
    intro S hS htS
    obtain ⟨S₁, hS₁, htS₁, hle₁⟩ :=
      ih (fun l hl => hsub l (by omega)) (fun l hl => hmin l (by omega))
        (fun l hl => ht l (by omega)) S hS htS
    -- one more level: Lemma 3.1, second claim, applied in the region R L
    have hL := one_group_minimizer arcs tl hd c hc (R L) U hU (J L) (R (L + 1))
      (hsub L (by omega)) (hmin L (by omega))
    obtain ⟨htJ, htR⟩ := ht L (by omega)
    obtain ⟨hmem, hsubB, hle⟩ := hL.2.1 t htJ htR S₁ hS₁ htS₁
    exact ⟨S₁ ∩ R (L + 1), hsubB, hmem, le_trans hle hle₁⟩
