-- Prove2me | Definitions.hex_e8.hex_9d.Def_WSubmissionThreeSumLightSharedReportingPair
-- name    : WSubmissionThreeSumLightSharedReportingPair
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:39:34.973348+00:00
-- url     : https://prove2.me/theorems/e89d8563-c37e-539e-8598-5d33f490499c
-- title:
--   W module Submission.ThreeSum.LightSharedReportingPair
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_7a.hex_46.Def_WSubmissionThreeSumLightSharedReportingLevels
import Definitions.hex_c9.hex_1d.Def_WSubmissionThreeSumSharedReportingBankSourceBounds
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Load the two independent source-band pointer cells for one shared pair -/

namespace ThreeSum.LightSharedReportingPair

open Light GlobalEncoding BlockIndexedQuery BlockSourceOccurrenceOrder
open SharedReportingBankLayout SharedReportingBankLevels SharedReportingBankSources

set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

/-- h,J,level count,first source bank,source-bank span,occurrence,B band,C
band,local choose/pair counts,metadata row,and first free payload. -/
def body (pLevels : ℕ) : Stmt :=
  .set 12 (v 3 +' v 6 *' v 4 +' k 2 *' v 5) ;;
  .set 13 (v 3 +' v 7 *' v 4 +' k 2 *' v 5 +' k 1) ;;
  .call pLevels [v 0,v 1,v 2,v 12,v 13,v 8,v 9,v 10,v 11] 14 ;;
  .set 0 (v 14)

def time (h J K : ℕ) : ℕ := LightSharedReportingLevels.time h J K+500
def program : Program := LightSharedReportingLevels.program ++ [body 64]
theorem program_length : program.length=66 := rfl

theorem program_meets {lim : Limits} {μ : ℕ → ℤ} {fB fC : ℕ → ℤ}
    {header NB NC g h J occ s i j K record base d : ℕ} {p shift : ℤ}
    (H : SourceBandBankData.Stored μ fB fC header NB NC g h J (2*h*J) occ p shift)
    (hs : s < LightBlockSourceCatalog.count h J)
    (hi : i < SourceBandPairSlices.count NB NC g)
    (hj : j < SourceBandPairSlices.count NB NC g)
    (hw : (lim.space : ℤ) ≤ lim.word) (hK : K ≤ LightSwitchDepth.depth J+1)
    (hsource : SourceBandBankData.finish header NB NC g h J (2*h*J) ≤ record)
    (hrecords : record+5*K ≤ base)
    (R : LightSharedReportingLevels.Resources lim base h J K g g (d+1)) :
    Meets lim program 65 d
      [h,J,K,SourceBandBankData.first header,SourceBandBankLayout.span h J (2*h*J),s,i,j,
        localChoose h,localPairs h,record,base] μ (time h J K)
      (fun result ν => result=(baseAt base h J K : ℤ) ∧
        Built ν record base h J K
          (leftSource p (SourceBandPartition.source NB g i) (fun t : Fin NB => fB t.val) (representative h J s))
          (rightSource p shift (SourceBandPartition.source NC g j) (fun t : Fin NC => fC t.val) (representative h J s)) ∧
        Kept μ ν record ∧ KeptBut μ ν base record (5*K)) := by
  have hleft := source_bounds (base := header) (cut := 2*h*J) hi hs
  have hright := source_bounds (base := header) (cut := 2*h*J) hj hs
  have hdata := source_pair H hi hj hs
  have hspace := R.space
  have hdepth := R.widthDepth
  have hstate := R.state
  have hbase : base ≤ lim.space := (Nat.le_add_right _ _).trans hspace
  have hleftAddr : leftCell header h J (2*h*J) i s < record := hleft.1.trans_le hsource
  have hrightAddr : rightCell header h J (2*h*J) j s < record := hright.2.1.trans_le hsource
  have hlNat : SourceBandBankData.first header+i*SourceBandBankLayout.span h J (2*h*J)+2*s < lim.space :=
    hleftAddr.trans_le (by omega)
  have hrNat : SourceBandBankData.first header+j*SourceBandBankLayout.span h J (2*h*J)+2*s+1 < lim.space :=
    hrightAddr.trans_le (by omega)
  have hlZ : (SourceBandBankData.first header : ℤ)+(i : ℤ)*(SourceBandBankLayout.span h J (2*h*J) : ℤ)+2*(s : ℤ) < (lim.space : ℤ) := by
    exact_mod_cast hlNat
  have hrZ : (SourceBandBankData.first header : ℤ)+(j : ℤ)*(SourceBandBankLayout.span h J (2*h*J) : ℤ)+2*(s : ℤ)+1 < (lim.space : ℤ) := by
    exact_mod_cast hrNat
  have hiNZ : (0 : ℤ) ≤ (i : ℤ)*(SourceBandBankLayout.span h J (2*h*J) : ℤ) := by positivity
  have hjNZ : (0 : ℤ) ≤ (j : ℤ)*(SourceBandBankLayout.span h J (2*h*J) : ℤ) := by positivity
  apply Meets.of_body (p := 65) (by rfl : program[65]?=some (body 64))
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (leftCell header h J (2*h*J) i s : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, leftCell,bankBase,SourceBandBankLayout.baseAt] <;> first | omega | (ring_nf; omega)) | omega | (simp [leftCell,bankBase,SourceBandBankLayout.baseAt] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, leftCell,bankBase,SourceBandBankLayout.baseAt] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (rightCell header h J (2*h*J) j s : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rightCell,bankBase,SourceBandBankLayout.baseAt] <;> first | omega | (ring_nf; omega)) | omega | (simp [rightCell,bankBase,SourceBandBankLayout.baseAt] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, rightCell,bankBase,SourceBandBankLayout.baseAt] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hc := (LightSharedReportingLevels.program_meets (d := d+1)
    (record := record) (base := base)
    (leftSource p (SourceBandPartition.source NB g i) (fun t : Fin NB => fB t.val) (representative h J s))
    (rightSource p shift (SourceBandPartition.source NC g j) (fun t : Fin NC => fC t.val) (representative h J s))
    hw hK hrecords hleftAddr hrightAddr (hleft.2.2.1.trans hsource) (hright.2.2.2.trans hsource) R
    (fun S _ => left_abs_le p NB g i h J s fB S)
    (fun S _ => right_abs_le p shift NC g j h J s fC S)
    hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2).append [body 64]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro result ν ⟨hresult,hbuilt,hkeep,hkeepBlock⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (baseAt base h J K : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresult] <;> first | omega | (ring_nf; omega)) | omega | (simp [hresult] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hresult] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,hbuilt,hkeep,hkeepBlock⟩

end ThreeSum.LightSharedReportingPair
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


