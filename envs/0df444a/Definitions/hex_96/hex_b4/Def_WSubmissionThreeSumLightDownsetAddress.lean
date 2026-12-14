-- Prove2me | Definitions.hex_96.hex_b4.Def_WSubmissionThreeSumLightDownsetAddress
-- name    : WSubmissionThreeSumLightDownsetAddress
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:37:18.943716+00:00
-- url     : https://prove2.me/theorems/96b40026-63d4-58d7-a3c6-66413338dc6d
-- title:
--   W module Submission.ThreeSum.LightDownsetAddress
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_d7.hex_b5.Def_WSubmissionThreeSumLightSubsetSetup
import Definitions.hex_da.hex_eb.Def_WSubmissionThreeSumLightSubsetOffset
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_f8.hex_c3.Def_WSubmissionThreeSumLightPascal
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# A fixed program for the complete compact downset address

The input gives a mask and its known cardinality. The program constructs
its own Pascal and power tables, computes the layer rank, scans the layer
offset, and returns their sum. No table-correctness or algorithmic runtime
premise is supplied by the caller.
-/

namespace ThreeSum.LightDownsetAddress

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def body (pFresh pOffset : ℕ) : Stmt :=
  .call pFresh [v 0,v 1,v 2,v 3] 4 ;;
  .call pOffset [v 3,v 0,v 1,v 0] 5 ;;
  .set 0 (v 4 +' v 5)

def time (L : ℕ) : ℕ := LightSubsetSetup.time L + LightSubsetOffset.time L + 30

theorem meets {pMain pFresh pBuild pFill pRow pLinear pPowers pRank pOffset : ℕ}
    (hmain : P[pMain]? = some (body pFresh pOffset))
    (C : LightSubsetSetup.Procs P pFresh pBuild pFill pRow pLinear pPowers pRank)
    (hoff : P[pOffset]? = some LightSubsetOffset.body)
    {μ : ℕ → ℤ} {L k m work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hm : IsMask L k m) (hd : d+L+4 ≤ lim.depth) :
    Meets lim P pMain d [L,k,m,work] μ (time L)
      (fun r μ' => r = (downsetRank L m : ℤ) ∧ Kept μ μ' work) := by
  have hk := hm.le_width
  have hword₀ : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hb : (2^(L+1) : ℕ) ≤ (L+1)*2^(L+1) := Nat.le_mul_of_pos_left _ (by omega)
    have hbZ : ((2^(L+1) : ℕ) : ℤ) ≤ (((L+1)*2^(L+1) : ℕ) : ℤ) := by
      exact_mod_cast hb
    exact hbZ.trans hword
  have hrank := (layerRank_lt hm).trans_le (Nat.choose_le_two_pow L k)
  have hoffset := LightSubsetOffset.layerOffset_bound L k
  have hscale := Nat.mul_le_mul_right (2^L) hk
  have hdouble := Nat.mul_le_mul_left (L+1)
    (show (2^L : ℕ) ≤ 2^(L+1) from Nat.pow_le_pow_right (by decide) (by omega))
  have hsumNat : layerRank L k m + layerOffset L k ≤ (L+1)*2^(L+1) := by
    nlinarith
  have hsum : (layerRank L k m : ℤ)+(layerOffset L k : ℤ) ≤ lim.word := by
    have hbZ : (layerRank L k m : ℤ)+(layerOffset L k : ℤ) ≤
        (((L+1)*2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hsumNat
    exact hbZ.trans hword
  have hrNonneg : (0 : ℤ) ≤ (layerRank L k m : ℤ) := Int.natCast_nonneg _
  have hoNonneg : (0 : ℤ) ≤ (layerOffset L k : ℤ) := Int.natCast_nonneg _
  apply Meets.of_body hmain
  unfold body time
  have hsetup := LightSubsetSetup.meets (d := d+1) (μ := μ) C hw hspace hword₀ hm (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hsetup _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hsetup) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
    on_goal -1 => (rintro rank μ₁ ⟨hr,hT,hPow,hKept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hscan := LightSubsetOffset.meets (d := d+1) hoff μ₁ hw (by omega) hword hT le_rfl hk
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hscan _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hscan) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
    on_goal -1 => (rintro offset μ₂ ⟨ho,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((layerRank L k m + layerOffset L k : ℕ)) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr,ho, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr,ho, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hr,ho, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨?_,hKept⟩
  simp [downsetRank,hm.2,Nat.add_comm]

def program : Program :=
  [body 1 8, LightSubsetSetup.body 2 6 7, buildBody 3 4, fillBody, rowBody 5,
    LightArray.linearBody, powTableBody, rankBody 7, LightSubsetOffset.body]

theorem program_procs : LightSubsetSetup.Procs program 1 2 3 4 5 6 7 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L k m work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hm : IsMask L k m) (hd : d+L+4 ≤ lim.depth) :
    Meets lim program 0 d [L,k,m,work] μ (time L)
      (fun r μ' => r = (downsetRank L m : ℤ) ∧ Kept μ μ' work) :=
  meets rfl program_procs rfl hw hspace hword hm hd

theorem time_bound (L : ℕ) : time L ≤ 1300*(L+1)^2 := by
  have h := LightSubsetSetup.time_bound L
  unfold time LightSubsetOffset.time
  nlinarith

end ThreeSum.LightDownsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


