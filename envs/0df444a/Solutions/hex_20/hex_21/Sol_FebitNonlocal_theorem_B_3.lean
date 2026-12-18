-- Prove2me | solution 1 for FebitNonlocal.theorem_B_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:38:30.130426+00:00
-- url     : https://prove2.me/submissions/0be1b325-b411-4e13-b078-148f8abdc05f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_5f.hex_7e.Def_FebitNonlocal_Fermion
import Theorems.hex_4b.hex_96.Thm_FebitNonlocal_result_I_N_party

universe u

open FebitNonlocal

/-- Every non-identity permutation of three labels is one of the five wirings. -/
lemma b3_mem_wirings3 (σ : Equiv.Perm (Fin 3)) (hσ : σ ≠ 1) : σ ∈ wirings3 := by
  revert σ
  decide

/-- The three-party wirings of Supplemental Material I are among the wirings of (B.1). -/
lemma b3_wiringsN_sub (σ : Equiv.Perm (Fin 3)) (hσ : σ ∈ wiringsN 3) : σ ∈ wirings3 := by
  apply b3_mem_wirings3
  rintro rfl
  simp [wiringsN, Equiv.Perm.cycleType_one] at hσ

theorem solution :
    ¬ ∃ S : LocalQStrategy.{u} 3, S.IsValid ∧
      ∀ σ ∈ wirings3, ∀ (a : Fin 3 → Outcome) (x : Fin 3 → Fin 2),
        S.prob σ a x = fermiProb (paperCoeffs 3) σ a x := by
  rintro ⟨S, hS, hprob⟩
  exact result_I_N_party.{u} 3 le_rfl ⟨S, hS, fun σ hσ a x => hprob σ (b3_wiringsN_sub σ hσ) a x⟩
