-- Prove2me | solution 1 for GlobalTheory.T.levelDatum_idempotent_rank_ge_of_generic_free_rows_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:48:14.912165+00:00
-- url     : https://prove2.me/submissions/0e273abc-bff0-4bd5-ae53-e200ccac1335

import Mathlib
import Definitions.hex_54.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankGeOfGenericFreeRowsFirst
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_f1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankGeOfGenericFreeRowsFirstStatement
import Theorems.hex_59.hex_4a.Thm_GlobalTheory_BadShare_rk_ge_of_isGeneric_of_s_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : Representation ℂ (GG g N) M), IsGeneric ρ → ∀ L : Lev g N, L.sharp = true → L.s = 0 → (1 - 1 / (g : ℝ)) * (g : ℝ) ^ L.k ≤ (rk ρ L.e : ℝ) := by
  first | exact @GlobalTheory.BadShare.rk_ge_of_isGeneric_of_s_eq_zero | exact GlobalTheory.BadShare.rk_ge_of_isGeneric_of_s_eq_zero | (intros; apply GlobalTheory.BadShare.rk_ge_of_isGeneric_of_s_eq_zero <;> assumption)
end _root_.GlobalTheory.T
