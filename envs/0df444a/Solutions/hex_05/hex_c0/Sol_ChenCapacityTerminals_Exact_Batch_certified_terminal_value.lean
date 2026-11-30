-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.certified_terminal_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:33:08.684714+00:00
-- url     : https://prove2.me/submissions/46f7b03c-67d1-47ab-9dc0-45c7809e9548

import Theorems.hex_1a.hex_90.Thm_ChenCapacityTerminals_Exact_Batch_one_group_minimizer
import Theorems.hex_1c.hex_ff.Thm_ChenCapacityTerminals_Exact_Batch_surviving_terminal_value

set_option autoImplicit false

open ChenCapacityTerminals.Exact.Batch

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (U : ℝ) (hU : 0 < U)
    -- regions of the recursion: R 0 is the nonroot set, R (j+1) the minimizing region in R j
    (R : ℕ → Finset V) (J : ℕ → Finset V) (l : ℕ)
    (hsub : ∀ j ≤ l, R (j + 1) ⊆ R j)
    (hmin : ∀ j ≤ l, ∀ X : Finset V, X ⊆ R j →
      (arcs.sum fun e => if tl e ∉ R (j + 1) ∧ hd e ∈ R (j + 1) then c e else 0) -
          U * (J j ∩ R (j + 1)).card ≤
        (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) - U * (J j ∩ X).card)
    -- the terminal t survives the levels before l and is certified (marked) at level l
    (t : V) (hsurv : ∀ j < l, t ∈ J j ∧ t ∈ R (j + 1)) (htJ : t ∈ J l) (htB : t ∉ R (l + 1)) :
    -- then t has pair value at least U in the original graph
    ∀ S : Finset V, S ⊆ R 0 → t ∈ S →
      U ≤ arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0 := by
  intro S hS htS
  obtain ⟨S', hS', htS', hle⟩ := surviving_terminal_value arcs tl hd c hc U hU R J l
    (fun j hj => hsub j hj.le) (fun j hj => hmin j hj.le) t hsurv S hS htS
  have h1 := (one_group_minimizer arcs tl hd c hc (R l) U hU (J l) (R (l + 1)) (hsub l le_rfl)
    (hmin l le_rfl)).1 t htJ htB S' hS' htS'
  linarith
