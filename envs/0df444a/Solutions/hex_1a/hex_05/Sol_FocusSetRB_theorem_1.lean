-- Prove2me | solution 1 for FocusSetRB.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T17:50:22.675879+00:00
-- url     : https://prove2.me/submissions/ca0e3edf-48dc-4e66-959f-e7e19985077d

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FocusSetRB_LPFeasible
import Definitions.hex_7e.hex_d7.Def_FocusSetRB_IsAperiodicUnichain
import Definitions.hex_06.hex_58.Def_FocusSetRB_IsSetExpansionSelector
import Theorems.hex_18.hex_d9.Thm_FocusSetRB_lemma_10
import Theorems.hex_1c.hex_92.Thm_FocusSetRB_theorem_1_relaxed

open FocusSetRB

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    {N k : ℕ} (hN : 1 ≤ N) (hk : (k : ℝ) = α * N)
    (sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ)
    (hsel : IsSetExpansionSelector α y sel)
    (rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (hrect : IsRectifier k rect)
    (S0 : Fin N → S) :
    Rstar M N k S0 - focusRminus M y sel rect S0 ∅ ≤
      256 * rmax M * lamW M y ^ 2 * (Fintype.card S : ℝ) ^ 2 / (beta α ^ 2 * Real.sqrt N) := by
  have h1 := lemma_10 M hα0 hα1 hN hk S0
  have h2 := theorem_1_relaxed M hα0 hα1 hy hU hN hk sel hsel rect hrect S0
  linarith
