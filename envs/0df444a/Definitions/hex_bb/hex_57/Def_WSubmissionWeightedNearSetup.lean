-- Prove2me | Definitions.hex_bb.hex_57.Def_WSubmissionWeightedNearSetup
-- name    : WSubmissionWeightedNearSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:39:18.748264+00:00
-- url     : https://prove2.me/theorems/bb576480-a9dc-5c92-9649-877bed63cf80
-- title:
--   W module Submission.Weighted.NearSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_b4.hex_4a.Def_WSubmissionWeightedNearDigits
import Definitions.hex_a7.hex_a3.Def_WSubmissionWeightedLightNearEnumerationMain
import Definitions.hex_43.hex_a7.Def_WSubmissionWeightedBankEnumeration
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_da.hex_1a.Def_WSubmissionWeightedEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! Actual per-query power table, canonical digits, active mask, and pruned near array. -/
namespace ThreeSum.LightWeightedNearSetup
open Light ThreeSum.LightSubsetAddress
open ThreeSum.WeightedEnumeration (digitCost)
open ThreeSum.TernaryJointType ThreeSum.WeightedBankEnumeration ThreeSum.TernaryCodeSemantics

set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

def body (pPowers pDigits pEnum : ℕ) : Stmt :=
  .call pPowers [v 4,k 2 *' v 0 +' k 1,k 2] 7 ;;
  .call pDigits [v 0,v 2,v 4,v 5,v 6] 7 ;;
  .call pEnum [v 0,v 1,k 0,v 3,v 4,v 5] 0

def time {N : ℕ} (Q : TritWord N) (D : ℕ) : ℕ := powTableTime (2*N+1)+
  LightWeightedNearDigits.time N+LightWeightedNearEnumeration.time (wordList Q) D+300

variable {lim : Limits} {P : Program}

theorem meets {pMain pPowers pDigits pDigit pErase pEnum pBranch N D dst powers caps active d : ℕ}
    (hmain : P[pMain]?=some (body pPowers pDigits pEnum))
    (hpowers : P[pPowers]?=some powTableBody)
    (hdigits : P[pDigits]?=some (LightWeightedNearDigits.body pDigit))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (henum : P[pEnum]?=some (LightWeightedNearEnumeration.body pBranch))
    (hbranch : P[pBranch]?=some (LightWeightedNearEnumeration.branchBody pEnum))
    (μ : ℕ → ℤ) (Q : TritWord N)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : powers+(2*N+1)≤lim.space)
    (hword : ((4^(N+1) : ℕ) : ℤ)≤lim.word)
    (hcontrol : ((3413539902549447179746664*N+3413539902549447179746924 : ℕ) : ℤ)≤lim.word)
    (hD : D≤3413539902549447179746664*N)
    (hdst : dst+(WeightedNearEnumeration.codes (wordList Q) D).length≤caps)
    (hcaps : caps+N≤active) (hactive : active+N≤powers)
    (hd : d+2*N+3≤lim.depth) :
    Meets lim P pMain d [N,D,address Q,dst,powers,caps,active] μ (time Q D)
      (fun r ν => r=((WeightedNearEnumeration.codes (wordList Q) D).length : ℤ) ∧
        Seg ν dst ((WeightedNearEnumeration.codes (wordList Q) D).map (fun c => (c : ℤ))) ∧
        Powers ν powers (2*N) ∧ (∀ i<N, ν (active+i)=1) ∧ Kept μ ν dst) := by
  have hbase : (2 : ℤ)≤lim.word := by
    have hp : 0<(4 : ℕ)^N := by positivity
    have hb : (2 : ℕ)≤4^(N+1) := by rw [pow_succ]; omega
    exact (Int.ofNat_le.mpr hb).trans hword
  have hRows : (WeightedNearEnumeration.codes (wordList Q) D).length=
      (WeightedNearEnumeration.words (wordList Q) D).length := WeightedNearEnumeration.codes_length _ _
  have hpowBound : ∀ j≤2*N+1, ((2^j : ℕ) : ℤ)≤lim.word := by
    intro j hj
    have hle : 2^j≤4^(N+1) := by
      rw [←LightTernaryEnumeration.pow_two_even]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Int.ofNat_le.mpr hle).trans hword
  have hpow := powTable_meets (d := d+1) (μ := μ) (dst := powers) (L := 2*N+1) (b := 2)
    hpowers hw hspace hpowBound
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hpow _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hpow) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightWeightedNearDigits.time,LightWeightedNearEnumeration.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightWeightedNearDigits.time,LightWeightedNearEnumeration.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightWeightedNearDigits.time,LightWeightedNearEnumeration.time] <;> omega)
    on_goal -1 => (rintro rp ν ⟨hPowSeg,hPowOutside⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hPowers := powers_of_segment hPowSeg
  have hdCall := LightWeightedNearDigits.meets (d := d+1) hdigits hdigit herase ν hw hspace (hpowBound _ le_rfl)
    (by omega) (address_lt_pow_two Q) hcaps hactive hPowers (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hdCall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hdCall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightWeightedNearDigits.time,LightWeightedNearEnumeration.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightWeightedNearDigits.time,LightWeightedNearEnumeration.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightWeightedNearDigits.time,LightWeightedNearEnumeration.time] <;> omega)
    on_goal -1 => (rintro rd ξ ⟨hCaps,hActive,hDigitsOutside⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hSpan : caps+(active+N-caps)=active+N := Nat.add_sub_of_le (by omega)
  have hPowers' : Powers ξ powers (2*N) := by
    intro i hi
    rw [hDigitsOutside _ (Or.inr (by omega))]
    exact hPowers i hi
  have hCapsSeg : Seg ξ caps ((wordList Q).map (fun q => (digitCost q : ℤ))) := by
    intro i hi
    have hin : i<N := by simpa only [List.bind_eq_flatMap,List.pure_def,←List.map_eq_flatMap,List.length_map,wordList_length] using hi
    have he : LightTernaryRank.digitAt N (address Q) i=(Q ⟨i,hin⟩).val := digit_eq Q ⟨i,hin⟩
    simpa [List.bind_eq_flatMap,List.pure_def,←List.map_eq_flatMap,wordList,List.getElem_map,he] using hCaps i hin
  have hEnumCall := LightWeightedNearEnumerationMain.meets henum hbranch hw hspace hword hcontrol
    (wordList Q) D 0 dst caps ξ (wordList_digits Q) (by simp) hD (by simp)
    (by omega) (by omega) (by simp; omega) hPowers' hCapsSeg (d+1) (by simp only [wordList_length]; omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hEnumCall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hEnumCall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightWeightedNearDigits.time,LightWeightedNearEnumeration.time,wordList_length] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightWeightedNearDigits.time,LightWeightedNearEnumeration.time,wordList_length] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightWeightedNearDigits.time,LightWeightedNearEnumeration.time,wordList_length] <;> omega)
    on_goal -1 => (rintro result η ⟨hCount,hSeg,hEnumOutside⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,?_,?_,?_,?_⟩
  · change result=((WeightedNearEnumeration.codes (wordList Q) D).length : ℤ)
    simpa only [←hRows] using hCount
  · simpa [LightWeightedNearEnumeration.output,WeightedNearEnumeration.codes_eq_map,List.bind_eq_flatMap,List.pure_def,←List.map_eq_flatMap,List.map_map,Function.comp_def] using hSeg
  · intro i hi
    change η (powers+i)=_
    rw [hEnumOutside _ (Or.inr (by omega))]
    exact hPowers' i hi
  · intro i hi
    change η (active+i)=1
    rw [hEnumOutside _ (Or.inr (by omega))]
    exact hActive i hi
  · intro x hx
    change η x=μ x
    rw [hEnumOutside _ (Or.inl hx),hDigitsOutside _ (Or.inl (by omega)),hPowOutside _ (Or.inl (by omega))]

theorem time_bound {N : ℕ} (Q : TritWord N) (D : ℕ) :
    time Q D≤3000*(N+1)^2*((WeightedNearEnumeration.codes (wordList Q) D).length+1) := by
  have he := LightWeightedNearEnumeration.time_bound (wordList Q) D
  simp only [wordList_length,←WeightedNearEnumeration.codes_length] at he
  unfold time LightWeightedNearDigits.time LightTernaryCodes.digitTime LightMaskErase.time powTableTime
  nlinarith only [he, Nat.zero_le (WeightedNearEnumeration.codes (wordList Q) D).length]

/-- Seven procedures, including the power-table and exact digit extraction. -/
def program : Program := [body 1 2 5,powTableBody,LightWeightedNearDigits.body 3,
  LightTernaryCodes.digitBody 4,LightMaskErase.body 4,
  LightWeightedNearEnumeration.body 6,LightWeightedNearEnumeration.branchBody 5]

@[simp] theorem program_length : program.length=7 := rfl

def program_meets {lim : Limits} {N D dst powers caps active d : ℕ} :=
  meets (lim := lim) (N := N) (D := D) (dst := dst) (powers := powers) (caps := caps) (active := active) (d := d)
    (P := program) (pMain := 0) (pPowers := 1) (pDigits := 2) (pDigit := 3) (pErase := 4)
    (pEnum := 5) (pBranch := 6) rfl rfl rfl rfl rfl rfl rfl

end ThreeSum.LightWeightedNearSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


