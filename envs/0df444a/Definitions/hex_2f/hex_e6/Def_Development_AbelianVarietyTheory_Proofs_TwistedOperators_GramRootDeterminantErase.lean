-- Prove2me | Definitions.hex_2f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantErase
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantErase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:28:49.113662+00:00
-- url     : https://prove2.me/theorems/2fe6350e-7811-4329-9819-6a2510989e3b
-- title:
--   Gram Root Determinant Erase
-- statement:
--   Definitions and structural lemmas for Gram Root Determinant Erase, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GramRootDeterminantErase.lean

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootDecomposeOrthogonalStatement
import Definitions.hex_29.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramDetOptionFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
namespace GlobalTheory.Chamber
def optInsertEquiv {α : Type} [DecidableEq α] (u : α) (s : Finset α) (hu : u ∉ s) :
    Option ↥s ≃ ↥(insert u s) where
  toFun o := o.elim ⟨u, Finset.mem_insert_self u s⟩ fun v => ⟨v.1, Finset.mem_insert_of_mem v.2⟩
  invFun w := if h : w.1 = u then none else some ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left h⟩
  left_inv o := by
    cases o with
    | none => simp
    | some v =>
      have : v.1 ≠ u := fun h => hu (h ▸ v.2)
      simp [this]
  right_inv w := by
    by_cases h : w.1 = u
    · simp only [h, dite_true, Option.elim]; exact Subtype.ext h.symm
    · simp only [h, dite_false, Option.elim]
end GlobalTheory.Chamber
namespace GlobalTheory.Chamber
end GlobalTheory.Chamber


