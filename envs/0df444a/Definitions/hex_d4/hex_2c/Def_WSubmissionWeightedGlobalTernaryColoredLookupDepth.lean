-- Prove2me | Definitions.hex_d4.hex_2c.Def_WSubmissionWeightedGlobalTernaryColoredLookupDepth
-- name    : WSubmissionWeightedGlobalTernaryColoredLookupDepth
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:36:03.783518+00:00
-- url     : https://prove2.me/theorems/d42c5d44-b8df-5f39-9b4d-1853667332f4
-- title:
--   W module Submission.Weighted.Global.TernaryColoredLookupDepth
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_36.hex_58.Def_WSubmissionWeightedGlobalTernaryColoredPostABI
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_aa.hex_4a.Def_WSubmissionThreeSumApspLangLibLogs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

namespace ThreeSum.WeightedGlobalColoredLookupDepth
open Light LightWeightedGlobalColoredSolver
set_option maxHeartbeats 1000000

theorem compute {lim : Limits} {P : Program} {d header len r : ℕ}
    (loc μ : ℕ→ℤ) (hloc : loc 5=(header : ℤ))
    (hread : μ (header+15)=(r : ℤ)) (hspace : header+16≤lim.space)
    (hw : (lim.space : ℤ)≤lim.word)
    (hword : ((len+2*len*r+16 : ℕ) : ℤ)≤lim.word) :
    Ends lim P d (.set 13 (k len *' H 15) ;; .set 14 (k 2 *' v 13)) ⟨loc,μ⟩ 11
      (fun σ=>σ.loc 13=(len*r : ℕ) ∧ σ.loc 14=(2*(len*r) : ℕ) ∧
        (∀i,i≠13→i≠14→σ.loc i=loc i) ∧ σ.mem=μ) := by
  have hprod : ((len*r : ℕ) : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr (show len*r≤len+2*len*r+16 by rw [Nat.mul_assoc]; omega)).trans hword
  have hdouble : ((2*(len*r) : ℕ) : ℤ)≤lim.word := by
    simpa only [Nat.mul_assoc] using (Int.ofNat_le.mpr (show 2*len*r≤len+2*len*r+16 by omega)).trans hword
  have he : (k len *' H 15).Gives lim ⟨loc,μ⟩ (len*r : ℕ) := by
    constructor
    · simp only [H,k,M,v,Expr.Safe,Expr.val,Limits.Addr,Op.eval,hloc,
        ←Int.natCast_add,Int.toNat_natCast,hread,←Int.natCast_mul]
      have hptr : ((header+15 : ℕ) : ℤ)<(lim.space : ℤ) := by exact_mod_cast (show header+15<lim.space by omega)
      simp only [abs_of_nonneg (Int.natCast_nonneg _)]
      repeat' apply And.intro
      all_goals first | trivial | omega
    · change (len : ℤ)*μ ((loc 5+15).toNat)=_
      rw [hloc,show ((header : ℤ)+15).toNat=header+15 by omega,hread]
      exact (Nat.cast_mul len r).symm
  apply Ends.setValThen (len*r : ℕ) (he := he) (hT := by simp [H,Expr.cost,k,M,v])
  apply Ends.setLast
  · refine ⟨?_,?_,?_,rfl⟩
    · simp
    · simp [Nat.cast_mul]
    · intro i h13 h14
      simp [Function.update_of_ne h13,Function.update_of_ne h14]
  · change (2 : ℤ)≤lim.word ∧ True ∧ |(2 : ℤ)*(Function.update loc 13 (len*r : ℕ)) 13|≤lim.word
    simp only [Function.update_self,true_and]
    change (2 : ℤ)≤lim.word ∧ |((2*(len*r) : ℕ) : ℤ)|≤lim.word
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact ⟨by omega,hdouble⟩
  · simp [H,M,Expr.cost,k,v]

end ThreeSum.WeightedGlobalColoredLookupDepth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


