-- Prove2me | Definitions.hex_b6.hex_59.Def_WSubmissionThreeSumLightStageLookup
-- name    : WSubmissionThreeSumLightStageLookup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:37:46.190349+00:00
-- url     : https://prove2.me/theorems/b659e331-4ca1-59f2-9965-4b323abdea23
-- title:
--   W module Submission.ThreeSum.LightStageLookup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0e.hex_23.Def_WSubmissionThreeSumLightZetaStages
import Definitions.hex_a2.hex_e9.Def_WSubmissionThreeSumLightBoxStages
import Definitions.hex_96.hex_b4.Def_WSubmissionThreeSumLightDownsetAddress
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_f8.hex_c3.Def_WSubmissionThreeSumLightPascal
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Executing a stored partial-zeta or box lookup

This fixed program computes the compact downset stride and the queried
subset rank from freshly built tables. It then reads exactly one stored
stage cell. The specialized contracts connect that machine read to the
forced-prefix sum and to the canonical sparse-box sum.
-/

namespace ThreeSum.LightStageLookup

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def readAddr {L : ℕ} (cut base j : ℕ) (S : Finset (Fin L)) : ℕ :=
  base+j*downsetCap L cut+subsetRank S

/-- Arguments: width, cutoff, cardinality, mask, stage, table base,
polynomial scratch base. -/
def body (pSize pAddress : ℕ) : Stmt :=
  .call pSize [v 0,v 1,v 6] 7 ;;
  .call pAddress [v 0,v 2,v 3,v 6] 8 ;;
  .set 0 (M (v 5 +' v 4 *' v 7 +' v 8))

def time (L : ℕ) : ℕ := LightDownsetSize.time L+LightDownsetAddress.time L+50

theorem meets {pMain pSize pAddress pSetup pBuild pFill pRow pLinear pPowers pRank pOffset : ℕ}
    (hmain : P[pMain]? = some (body pSize pAddress))
    (hSize : P[pSize]? = some (LightDownsetSize.body pSetup pOffset))
    (hAddress : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    {μ : ℕ → ℤ} {L cut base j work d : ℕ} (S : Finset (Fin L)) (value : ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hS : S.card ≤ cut) (hj : j ≤ L)
    (hread : μ (readAddr cut base j S) = value) (hd : d+L+5 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,S.card,subsetMask S,j,base,work] μ (time L)
      (fun r μ' => r = value ∧ Kept μ μ' work) := by
  have hr := subsetRank_lt hS
  have hmul := Nat.mul_le_mul_right (downsetCap L cut) (Nat.succ_le_succ hj)
  have haddr : readAddr cut base j S < work := by
    unfold readAddr
    simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at hmul hdata
    omega
  have hindex : j*downsetCap L cut ≤ readAddr cut base j S := by unfold readAddr; omega
  apply Meets.of_body hmain
  unfold body time
  have hs := LightDownsetSize.meets (d := d+1) (μ := μ)
    hSize C hOffset hw hspace hword hcut (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time,LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time,LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightDownsetSize.time,LightDownsetAddress.time] <;> omega)
    on_goal -1 => (rintro cap μ₁ ⟨hcap,hkeep₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have ha := LightDownsetAddress.meets (d := d+1) (μ := μ₁)
    hAddress C hOffset hw hspace hword (subsetMask_isMask S) (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (ha _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (ha) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time,LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time,LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightDownsetSize.time,LightDownsetAddress.time] <;> omega)
    on_goal -1 => (rintro rank μ₂ ⟨hrank,hkeep₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hrankS : rank = (subsetRank S : ℤ) := hrank
  have hread₂ : μ₂ (readAddr cut base j S) = value :=
    (hkeep₂ _ haddr).trans ((hkeep₁ _ haddr).trans hread)
  have haddrZ : ((base : ℤ)+(j : ℤ)*(downsetCap L cut : ℤ)+(subsetRank S : ℤ)).toNat =
      readAddr cut base j S := by
    have hh : (base : ℤ)+(j : ℤ)*(downsetCap L cut : ℤ)+(subsetRank S : ℤ) =
        (readAddr cut base j S : ℤ) := by simp [readAddr]
    rw [hh,Int.toNat_natCast]
  have hreadZ : μ₂ (((base : ℤ)+(j : ℤ)*(downsetCap L cut : ℤ)+(subsetRank S : ℤ)).toNat) = value := by
    rw [haddrZ,hread₂]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (value) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcap,hrankS,hreadZ,readAddr,LightDownsetSize.time,LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcap,hrankS,hreadZ,readAddr,LightDownsetSize.time,LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hcap,hrankS,hreadZ,readAddr,LightDownsetSize.time,LightDownsetAddress.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨by simp,hkeep₁.trans hkeep₂⟩

def program : Program :=
  [body 1 2,LightDownsetSize.body 3 10,LightDownsetAddress.body 3 10,
    LightSubsetSetup.body 4 8 9,buildBody 5 6,fillBody,rowBody 7,
    LightArray.linearBody,powTableBody,rankBody 9,LightSubsetOffset.body]

theorem program_procs : LightSubsetSetup.Procs program 3 4 5 6 7 8 9 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut base j work d : ℕ}
    (S : Finset (Fin L)) (value : ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hS : S.card ≤ cut) (hj : j ≤ L)
    (hread : μ (readAddr cut base j S) = value) (hd : d+L+5 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,S.card,subsetMask S,j,base,work] μ (time L)
      (fun r μ' => r = value ∧ Kept μ μ' work) :=
  meets rfl rfl rfl program_procs rfl S value hw hcut hdata hspace hword hS hj hread hd

theorem box_program_meets {μ : ℕ → ℤ} {L cut base j work d : ℕ}
    (flags : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hflags : flags.card ≤ cut) (hj : j ≤ L)
    (hstored : LightBoxStages.StoredThrough μ base cut weight L) (hd : d+L+5 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,flags.card,subsetMask flags,j,base,work] μ (time L)
      (fun r μ' => r = SparseBoxes.boxSum flags (flags ∩ BoxStages.initialCoords L j) weight ∧
        Kept μ μ' work) := by
  apply program_meets flags _ hw hcut hdata hspace hword hflags hj ?_ hd
  simpa only [readAddr,LightBoxStages.stageBase] using
    LightBoxStages.stored_box_lookup hstored hj flags hflags

theorem forced_program_meets {μ : ℕ → ℤ} {L cut base j work d : ℕ}
    (pre tail : Finset (Fin L)) (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcard : (pre ∪ tail).card ≤ cut) (hj : j ≤ L)
    (hp : Disjoint pre (SubsetStages.suffix L j)) (ht : tail ⊆ SubsetStages.suffix L j)
    (hstored : LightZetaStages.StoredThrough μ base cut f L) (hd : d+L+5 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,(pre ∪ tail).card,subsetMask (pre ∪ tail),j,base,work] μ (time L)
      (fun r μ' => r = ∑ x ∈ tail.powerset, f (pre ∪ x) ∧ Kept μ μ' work) := by
  apply program_meets (pre ∪ tail) _ hw hcut hdata hspace hword hcard hj ?_ hd
  simpa only [readAddr,LightZetaStages.stageBase] using
    LightZetaStages.stored_forced_lookup hstored hj pre tail hp ht hcard

theorem time_bound (L : ℕ) : time L ≤ 2800*(L+1)^2 := by
  have hs := LightDownsetSize.time_bound L
  have ha := LightDownsetAddress.time_bound L
  have hp : 1 ≤ (L+1)^2 := Nat.one_le_pow' 2 L
  unfold time
  omega

end ThreeSum.LightStageLookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


