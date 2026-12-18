-- Prove2me | solution 1 for BoundInfo.eq_J_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:48:54.8131+00:00
-- url     : https://prove2.me/submissions/a534b02b-f890-4583-9bfb-19f241194864
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_f5.hex_a1.Def_BoundInfo_PauwelsFormationCost
import Definitions.hex_b9.hex_36.Def_BoundInfo_QuantumStates
import Theorems.hex_ec.hex_e3.Thm_BoundInfo_appendix_G
import Theorems.hex_3a.hex_ac.Thm_BoundInfo_eq_J_4_J_9

set_option autoImplicit false

open Classical

open BoundInfo
/-- Eq. (J.12), arXiv:2607.25838v2, p. 22 (bound information from α-adapted measurements of a
purification of `σ_α`): for every `2 ≤ α ≤ 4`, the outcome law `(X, Y, Z)` of Alice's and Bob's
POVMs (J.2) and Eve's α-adapted POVM (J.3)-(J.4) on the canonical purification `|Ψ_α⟩` (I.48)
satisfies `S(X;Y‖Z) = 0 < I(X;Y↓Z) ≤ I_form(X;Y|Z)`. Eve is the classical outcome `Z` (the paper:
"These statements concern the specified classical measurements of a purification"). This covers
the bound-entangled members `3 < α ≤ 4` and the separable members `2 ≤ α ≤ 3`. -/
theorem solution (α : ℝ) (h₂ : 2 ≤ α) (h₄ : α ≤ 4) :
    secretKeyRate (adaptedLaw α) = 0 ∧ 0 < intrinsicInfo (adaptedLaw α) ∧
      intrinsicInfo (adaptedLaw α) ≤ formationCost (adaptedLaw α) := by
  obtain ⟨-, -, -, -, -, hlaw, hδ, h2δ, hlt, -, h4δ⟩ := eq_J_4_J_9 α h₂ h₄
  have h21 : Real.sqrt 21 < 21 := by
    rw [show (21 : ℝ) = Real.sqrt (21 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h21p : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  have ht0 : 0 < 1 / 2 - Real.sqrt 21 / 42 := by linarith
  have ht1 : 1 / 2 - Real.sqrt 21 / 42 < 1 / 2 := by linarith
  have hε1 : 2 * gDelta (1 / 2 - Real.sqrt 21 / 42) < 4 / 5 := by rw [h2δ]; exact hlt
  have hε2 : (4 / 5 : ℝ) ≤ 4 * gDelta (1 / 2 - Real.sqrt 21 / 42) *
      (1 - gDelta (1 / 2 - Real.sqrt 21 / 42)) := by rw [h4δ]; norm_num
  rw [hlaw]
  exact appendix_G.1 _ _ ht0 ht1 hε1 hε2
