-- Prove2me | solution 1 for BurauFaithful.burau_injective_on_brun4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:28:49.192288+00:00
-- url     : https://prove2.me/submissions/27cd1287-f86f-496b-ae6e-f6c1d9860ec0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau
import Definitions.hex_12.hex_3a.Def_BurauFaithful_Brunnian4
import Definitions.hex_54.hex_49.Def_BurauFaithful_StandardInclusion
import Definitions.hex_af.hex_68.Def_BurauFaithful_MoodyPolynomial
import Theorems.hex_1c.hex_94.Thm_BurauFaithful_moody_theorem_2_3
import Theorems.hex_82.hex_66.Thm_BurauFaithful_moody_obstruction_brun4
import Theorems.hex_3a.hex_ed.Thm_BurauFaithful_burau_ker_le_ker_succ

set_option autoImplicit false

open BurauFaithful

theorem solution : ∀ x ∈ brun4, burauRep 4 x = 1 → x = 1 := by
  intro x hx hρ
  by_contra hne
  obtain ⟨y, Γ, hM⟩ := moody_obstruction_brun4 x hx hne
  have hconj : burauRep 4 (y * x * y⁻¹) = 1 := by
    rw [map_mul, map_mul, hρ, mul_one, ← map_mul, mul_inv_cancel, map_one]
  exact moody_theorem_2_3 2 _ Γ hM (burau_ker_le_ker_succ 4 _ hconj)
