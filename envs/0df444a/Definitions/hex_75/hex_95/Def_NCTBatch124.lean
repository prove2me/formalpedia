-- Prove2me | Definitions.hex_75.hex_95.Def_NCTBatch124
-- name    : NCTBatch124
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:28:02.921215+00:00
-- url     : https://prove2.me/theorems/759587bd-b074-5b3f-9d6b-d02313c71654
-- title:
--   Effective finite choice in the cost model
-- statement:
--   A finite selection operation can be implemented by a program on the coded alternatives. This operation supplies deterministic case distinctions in later program constructions.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Cost/FiniteChoice.lean

import Definitions.hex_05.hex_85.Def_NCTBatch106

/- MIPRE.Foundations.Cost.FiniteChoice -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Finite choice of polynomial-time programs

Only the fixed finite control alphabet is enumerated. Every selected branch
still executes its own uniform program on the complete runtime input.
-/

noncomputable section
namespace MIPRE.Cost.PolyTimeFun
variable {T α β : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]
  [SizedEncoding α] [SizedEncoding β]

/-- A finite decision chain, with a specified default outside its domain. -/
def chooseList (select : PolyTimeFun α T) (branch : T → PolyTimeFun α β)
    (fallback : PolyTimeFun α β) : List T → PolyTimeFun α β
  | [] => fallback
  | t :: ts => ite ((finiteFunction (fun u : T => decide (u = t))).comp select)
      (branch t) (chooseList select branch fallback ts)

theorem chooseList_apply (select : PolyTimeFun α T) (branch : T → PolyTimeFun α β)
    (fallback : PolyTimeFun α β) (ts : List T) (x : α) (h : select x ∈ ts) :
    chooseList select branch fallback ts x = branch (select x) x := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    simp only [chooseList, ite_apply, comp_apply, finiteFunction_apply, decide_eq_true_eq]
    by_cases he : select x = t
    · simp [he]
    · rw [if_neg he]
      exact ih ((List.mem_cons.mp h).resolve_left he)

/-- Select a program over a fixed finite alphabet. The fallback is unreachable
on encoded inputs and does not add any computability assumption. -/
def choose (select : PolyTimeFun α T) (branch : T → PolyTimeFun α β)
    (fallback : PolyTimeFun α β) : PolyTimeFun α β :=
  chooseList select branch fallback Finset.univ.toList

@[simp] theorem choose_apply (select : PolyTimeFun α T) (branch : T → PolyTimeFun α β)
    (fallback : PolyTimeFun α β) (x : α) :
    choose select branch fallback x = branch (select x) x :=
  chooseList_apply select branch fallback _ x (by simp)

end MIPRE.Cost.PolyTimeFun
end

end


