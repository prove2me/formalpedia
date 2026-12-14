-- Prove2me | Definitions.hex_f3.hex_3d.Def_WSubmissionWeightedFrozen
-- name    : WSubmissionWeightedFrozen
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:35:13.355554+00:00
-- url     : https://prove2.me/theorems/f33decd9-274c-5b4b-aec3-db9666c7273f
-- title:
--   W module Submission.Weighted.Frozen
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fa.hex_ae.Def_WSubmissionThreeSumLightTernaryQueryLookup
import Definitions.hex_cb.hex_0d.Def_WSubmissionThreeSumLightTernaryCodes
import Definitions.hex_8d.hex_3b.Def_WSubmissionThreeSumTernaryReconstruction
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-!
# Recursive frozen-coordinate query program

The program performs physical bank/memo lookups and uses the checked bit
deletion and digit routines. A coordinate branches only to digits actually
read by its inverse formula. The full recursive execution and global tree
cost contract is not asserted by this module; those are the remaining
integration obligation.
-/

namespace ThreeSum.LightWeightedFrozenQuery

open Light

/-- Child arguments preserve the physical bank/memo layout and freeze the
current coordinate by decrementing the remaining coordinate count. -/
def childArgs (code rankDrop : Expr) : List Expr :=
  [v 0,v 16,v 2 -' rankDrop,v 3,code,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12]

/-- Arguments: total trits, remaining coordinates, current rank, bank cutoff,
current code, bank code/count/value bases, near code/count/product bases,
powers base, lookup width. Bank values contain every suffix inverse stage.
-/
def body (pSelf pLookup pDigit pZero pErase : ℕ) : Stmt :=
  .ite (v 2 ≤' v 3)
    (.call pLookup [v 5,v 6,v 4,v 7,v 11,v 12,v 1] 0)
    (.ite (v 1 =' k 0)
      (.call pLookup [v 8,v 9,v 4,v 10,v 11,v 12,k 0] 0)
      (.set 16 (v 1 -' k 1) ;;
        .call pDigit [k 2 *' v 0,k 2 *' (v 0 -' v 1),
          k 2 *' (v 0 -' v 1) +' k 1,v 4,v 11] 13 ;;
        .call pZero [k 2 *' v 0,k 2 *' (v 0 -' v 1),
          k 2 *' (v 0 -' v 1) +' k 1,v 4,v 11] 14 ;;
        .call pErase [k 2 *' v 0,k 2 *' (v 0 -' v 1) +' k 1,
          v 4,k 2 *' v 0,v 11] 15 ;;
        .ite (v 13 =' k 0)
          (.call pSelf (childArgs (v 14) (k 0)) 0)
          (.ite (v 13 =' k 1)
            (.call pSelf (childArgs (v 14) (k 1705524319087108937388754)) 18 ;;
              .call pSelf (childArgs (v 15) (k 0)) 19 ;;
              .set 0 (v 19 -' v 18))
            (.call pSelf (childArgs (v 14) (k 3413539902549447179746664)) 18 ;;
              .call pSelf (childArgs (v 15) (k 1708015583462338242357910)) 19 ;;
              .call pSelf (childArgs (v 4) (k 0)) 20 ;;
              .set 0 (v 20 -' k 2 *' v 19 +' v 18)))))

def program : Program :=
  [body 0 1 3 4 5,LightTernaryQueryLookup.body 2,
    LightBandLookup.searchBody 2,LightTernaryCodes.digitBody 5,
    LightTernaryCodes.zeroBody 5,LightMaskErase.body 5]

theorem program_main : program[0]? = some (body 0 1 3 4 5) := rfl
theorem program_lookup : program[1]? = some (LightTernaryQueryLookup.body 2) := rfl
theorem program_search : program[2]? = some (LightBandLookup.searchBody 2) := rfl
theorem program_digit : program[3]? = some (LightTernaryCodes.digitBody 5) := rfl
theorem program_zero : program[4]? = some (LightTernaryCodes.zeroBody 5) := rfl
theorem program_erase : program[5]? = some (LightMaskErase.body 5) := rfl

def inputs (N K rank cut : ℕ) (code : ℤ)
    (bankCodes bankCount bankValues nearCodes nearCount nearValues powers L : ℕ) : List ℤ :=
  [N,K,rank,cut,code,bankCodes,bankCount,bankValues,nearCodes,nearCount,nearValues,powers,L]

variable {lim : Limits} {P : Program}

/-- The bank exit is an actual procedure call to the checked physical lookup.
This closes the first base case of the recursive query execution contract.
-/
theorem bank_exit_meets {pMain pLookup pSelf pDigit pZero pErase d t : ℕ}
    (hmain : P[pMain]? = some (body pSelf pLookup pDigit pZero pErase))
    (N K rank cut bankCodes bankCount bankValues nearCodes nearCount nearValues powers L : ℕ)
    (code value : ℤ) (μ : ℕ → ℤ) (hbank : rank ≤ cut)
    (hone : 1 ≤ lim.word)
    (hcutWord : (cut : ℤ)+1 ≤ lim.word)
    (hargs : ∀ x ∈ inputs N K rank cut code bankCodes bankCount bankValues
      nearCodes nearCount nearValues powers L, |x| ≤ lim.word)
    (hd : d+1 ≤ lim.depth)
    (hlookup : Meets lim P pLookup (d+1)
      [bankCodes,bankCount,code,bankValues,powers,L,K] μ t
      (fun r μ' => r=value ∧ μ'=μ)) :
    Meets lim P pMain d (inputs N K rank cut code bankCodes bankCount bankValues
      nearCodes nearCount nearValues powers L) μ (t+80)
      (fun r μ' => r=value ∧ μ'=μ) := by
  have hr := abs_le.mp (hargs rank (by simp [inputs]))
  have ht := abs_le.mp (hargs cut (by simp [inputs]))
  have hb := abs_le.mp (hargs bankCodes (by simp [inputs]))
  have hn := abs_le.mp (hargs bankCount (by simp [inputs]))
  have hc := abs_le.mp (hargs code (by simp [inputs]))
  have hv := abs_le.mp (hargs bankValues (by simp [inputs]))
  have hp := abs_le.mp (hargs powers (by simp [inputs]))
  have hL := abs_le.mp (hargs L (by simp [inputs]))
  have hK := abs_le.mp (hargs K (by simp [inputs]))
  apply Meets.of_body hmain
  unfold body inputs
  refine Ends.iteLast (fun hyes => ?_) (fun hno => ?_) (by (focus
                                                             try have := Std.space_le (by assumption)
                                                             try have := Std.const_le (by assumption)
                                                             simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
  · (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hlookup _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hlookup) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro r μ' hout <;> try with_unfolding_none refine Ends.skip ?_))
    exact hout
  · exfalso
    apply hno
    simpa using (show (rank : ℤ) ≤ (cut : ℤ) by exact_mod_cast hbank)

/-- The outside-bank terminal exit loads the full product from the near memo. -/
theorem memo_exit_meets {pMain pLookup pSelf pDigit pZero pErase d t : ℕ}
    (hmain : P[pMain]? = some (body pSelf pLookup pDigit pZero pErase))
    (N rank cut bankCodes bankCount bankValues nearCodes nearCount nearValues powers L : ℕ)
    (code value : ℤ) (μ : ℕ → ℤ) (hbank : cut < rank)
    (hone : 1 ≤ lim.word)
    (hcutWord : (cut : ℤ)+1 ≤ lim.word)
    (hargs : ∀ x ∈ inputs N 0 rank cut code bankCodes bankCount bankValues
      nearCodes nearCount nearValues powers L, |x| ≤ lim.word)
    (hd : d+1 ≤ lim.depth)
    (hlookup : Meets lim P pLookup (d+1)
      [nearCodes,nearCount,code,nearValues,powers,L,0] μ t
      (fun r μ' => r=value ∧ μ'=μ)) :
    Meets lim P pMain d (inputs N 0 rank cut code bankCodes bankCount bankValues
      nearCodes nearCount nearValues powers L) μ (t+100)
      (fun r μ' => r=value ∧ μ'=μ) := by
  have hr := abs_le.mp (hargs rank (by simp [inputs]))
  have ht := abs_le.mp (hargs cut (by simp [inputs]))
  have hb := abs_le.mp (hargs nearCodes (by simp [inputs]))
  have hn := abs_le.mp (hargs nearCount (by simp [inputs]))
  have hc := abs_le.mp (hargs code (by simp [inputs]))
  have hv := abs_le.mp (hargs nearValues (by simp [inputs]))
  have hp := abs_le.mp (hargs powers (by simp [inputs]))
  have hL := abs_le.mp (hargs L (by simp [inputs]))
  have hzero := abs_le.mp (hargs 0 (by simp [inputs]))
  apply Meets.of_body hmain
  unfold body inputs
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((rank : ℤ) ≤ (cut : ℤ)) (fun hyes => ?_) (fun hno => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · exfalso
    omega
  · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((0 : ℤ) = 0) (fun hyes => ?_) (fun hno => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hlookup _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hlookup) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro r μ' hout <;> try with_unfolding_none refine Ends.skip ?_))
      exact hout
    · exfalso
      exact hno rfl

end ThreeSum.LightWeightedFrozenQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


