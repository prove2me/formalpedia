-- Prove2me | Definitions.hex_01.hex_f3.Def_WSubmissionThreeSumLightDownsetSize
-- name    : WSubmissionThreeSumLightDownsetSize
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:34:50.922521+00:00
-- url     : https://prove2.me/theorems/01f34a54-aca2-56f9-b0fb-061dd3afde73
-- title:
--   W module Submission.ThreeSum.LightDownsetSize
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
# Computing the compact downset size

The program builds a Pascal table, scans all preceding layers, and adds
the final binomial coefficient. The table stride used by the transform
is therefore computed by an actual fixed program.
-/

namespace ThreeSum.LightDownsetSize

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Arguments: width, cutoff, polynomial scratch base. -/
def body (pSetup pOffset : ℕ) : Stmt :=
  .call pSetup [v 0,k 0,k 0,v 2] 3 ;;
  .call pOffset [v 2,v 0,v 1,v 0] 4 ;;
  .set 0 (v 4 +' M (v 2 +' v 0 *' (v 0 +' k 1) +' v 1))

def time (L : ℕ) : ℕ := LightSubsetSetup.time L+LightSubsetOffset.time L+60

theorem cap_eq {L cut : ℕ} (hcut : cut ≤ L) :
    downsetCap L cut = layerOffset L cut+L.choose cut := by
  simp only [downsetCap,Nat.min_eq_left hcut,layerOffset_succ]

theorem meets {pMain pSetup pBuild pFill pRow pLinear pPowers pRank pOffset : ℕ}
    (hmain : P[pMain]? = some (body pSetup pOffset))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    {μ : ℕ → ℤ} {L cut work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hd : d+L+4 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,work] μ (time L)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧ Kept μ μ' work) := by
  have hword₀ : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^(L+1) : ℕ) ≤ (L+1)*2^(L+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hh : ((2^(L+1) : ℕ) : ℤ) ≤
      (((L+1)*2^(L+1) : ℕ) : ℤ)).trans hword
  have hpow : (2^L : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsmall := LightSubsetOffset.layerOffset_bound L cut
  have hchoose := Nat.choose_le_two_pow L cut
  have hprod := Nat.mul_le_mul hcut hpow
  have hbound : downsetCap L cut ≤ (L+1)*2^(L+1) := by
    rw [cap_eq hcut]
    nlinarith
  have hboundZ : (downsetCap L cut : ℤ) ≤ lim.word :=
    (by exact_mod_cast hbound : (downsetCap L cut : ℤ) ≤
      (((L+1)*2^(L+1) : ℕ) : ℤ)).trans hword
  have hcast : (L : ℤ)*((L : ℤ)+1) = ((L*(L+1) : ℕ) : ℤ) := by push_cast; rfl
  apply Meets.of_body hmain
  unfold body time
  have hs := LightSubsetSetup.meets (d := d+1) (μ := μ) (L := L) (k := 0) (m := 0)
    C hw hspace hword₀ (by simp) (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time,LightSubsetOffset.time,buildTime,rowTime, LightArray.linearTime,powTableTime,rankTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time,LightSubsetOffset.time,buildTime,rowTime, LightArray.linearTime,powTableTime,rankTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time,LightSubsetOffset.time,buildTime,rowTime, LightArray.linearTime,powTableTime,rankTime] <;> omega)
    on_goal -1 => (rintro _ μ₁ ⟨_,hTable,_,hKept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have ho := LightSubsetOffset.meets (d := d+1) hOffset μ₁ hw (by omega) hword hTable le_rfl hcut
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (ho _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (ho) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time,LightSubsetOffset.time,buildTime,rowTime, LightArray.linearTime,powTableTime,rankTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time,LightSubsetOffset.time,buildTime,rowTime, LightArray.linearTime,powTableTime,rankTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time,LightSubsetOffset.time,buildTime,rowTime, LightArray.linearTime,powTableTime,rankTime] <;> omega)
    on_goal -1 => (rintro off μ₂ ⟨hoff,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  have hread := hTable L le_rfl cut hcut
  have hcell := cell_offset_lt (show L ≤ L from le_rfl) hcut
  have haddr : ((work : ℤ)+(L : ℤ)*((L : ℤ)+1)+(cut : ℤ)).toNat = work+L*(L+1)+cut := by
    have hh : (work : ℤ)+(L : ℤ)*((L : ℤ)+1)+(cut : ℤ) = ((work+L*(L+1)+cut : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hh,Int.toNat_natCast]
  have hreadZ : μ₁ (((work : ℤ)+(L : ℤ)*((L : ℤ)+1)+(cut : ℤ)).toNat) = (L.choose cut : ℤ) := by
    rw [haddr,hread]
  have hsum : (layerOffset L cut : ℤ)+(L.choose cut : ℤ) = (downsetCap L cut : ℤ) := by
    rw [cap_eq hcut,Nat.cast_add]
  have hn₁ : (0 : ℤ) ≤ layerOffset L cut := Int.natCast_nonneg _
  have hn₂ : (0 : ℤ) ≤ L.choose cut := Int.natCast_nonneg _
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (downsetCap L cut : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hoff,hreadZ,hsum, LightSubsetSetup.time,LightSubsetOffset.time,buildTime,rowTime, LightArray.linearTime,powTableTime,rankTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hoff,hreadZ,hsum, LightSubsetSetup.time,LightSubsetOffset.time,buildTime,rowTime, LightArray.linearTime,powTableTime,rankTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hoff,hreadZ,hsum, LightSubsetSetup.time,LightSubsetOffset.time,buildTime,rowTime, LightArray.linearTime,powTableTime,rankTime] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨by simp,hKept⟩

def program : Program :=
  [body 1 8,LightSubsetSetup.body 2 6 7,buildBody 3 4,fillBody,rowBody 5,
    LightArray.linearBody,powTableBody,rankBody 7,LightSubsetOffset.body]

theorem program_procs : LightSubsetSetup.Procs program 1 2 3 4 5 6 7 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hd : d+L+4 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,work] μ (time L)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧ Kept μ μ' work) :=
  meets rfl program_procs rfl hw hspace hword hcut hd

theorem time_bound (L : ℕ) : time L ≤ 1400*(L+1)^2 := by
  have hh := LightSubsetSetup.time_bound L
  have hp : 1 ≤ (L+1)^2 := Nat.one_le_pow' 2 L
  unfold time LightSubsetOffset.time
  nlinarith

end ThreeSum.LightDownsetSize
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


