-- Prove2me | solution 1 for NPcoNP.NP_ne_coNP_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:02:33.534315+00:00
-- url     : https://prove2.me/submissions/23039c6c-1b58-413a-a9df-48e8fdf23aa1

import Mathlib
import Definitions.hex_c3.hex_fc.Def_FC_BitstringEncoding
import Definitions.hex_a9.hex_f0.Def_FC_Complexity
open NPcoNP
open Set
theorem solution : NP ≠ coNP ↔ ∃ L : DecisionProblem, L ∈ NP ∧ Lᶜ ∉ NP := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    apply h
    ext L
    constructor
    · intro hL
      exact hc L hL
    · intro hL
      have := hc _ hL
      simpa [coNP, compl_compl] using this
  · rintro ⟨L, hL, hc⟩ h
    apply hc
    have : L ∈ coNP := h ▸ hL
    exact this

