-- Prove2me | Definitions.hex_db.hex_0f.Def_WSubmissionThreeSumLightQueryBox
-- name    : WSubmissionThreeSumLightQueryBox
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:41:20.731144+00:00
-- url     : https://prove2.me/theorems/db0f49eb-c0a7-5c77-987c-fb170982af30
-- title:
--   W module Submission.ThreeSum.LightQueryBox
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_b6.hex_59.Def_WSubmissionThreeSumLightStageLookup
import Definitions.hex_4f.hex_bc.Def_WSubmissionThreeSumLightMaskMinimum
import Definitions.hex_6c.hex_fd.Def_WSubmissionThreeSumMaskDifference
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_f8.hex_c3.Def_WSubmissionThreeSumLightPascal
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Executing a canonical sparse-query box

Given valid masks `U ⊆ Q`, the program subtracts their masks and
cardinalities, computes the least missing coordinate itself, computes
the compact stage address, and reads the signed box sum. The empty
missing set uses the final prefix stage. No address or minimum is
provided as advice.
-/

namespace ThreeSum.LightQueryBox

open Light ThreeSum.SubsetAddress ThreeSum.MaskDifference
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Arguments: width, cutoff, Q cardinality and mask, U cardinality and
mask, box-table base, polynomial scratch base. -/
def body (pMinimum pLookup : ℕ) : Stmt :=
  .set 8 (v 2 -' v 4) ;;
  .set 9 (v 3 -' v 5) ;;
  .ite (v 5 =' k 0) (.set 10 (v 0))
    (.call pMinimum [v 0,v 5,v 7] 10) ;;
  .call pLookup [v 0,v 1,v 8,v 9,v 10,v 6,v 7] 0

def time (L : ℕ) : ℕ := LightMaskMinimum.time L+LightStageLookup.time L+120

theorem meets
    {pMain pMinimum pLookup pSize pAddress pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ}
    (hmain : P[pMain]? = some (body pMinimum pLookup))
    (hMinimum : P[pMinimum]? = some (LightMaskMinimum.body pPowers pErase))
    (hLookup : P[pLookup]? = some (LightStageLookup.body pSize pAddress))
    (hSize : P[pSize]? = some (LightDownsetSize.body pSetup pOffset))
    (hAddress : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L cut base work d : ℕ}
    (Q U : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hU : U ⊆ Q) (hflags : (Q \ U).card ≤ cut)
    (hstored : LightBoxStages.StoredThrough μ base cut weight L)
    (hd : d+L+6 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,Q.card,subsetMask Q,U.card,subsetMask U,base,work] μ (time L)
      (fun r μ' => r = SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight ∧
        Kept μ μ' work) := by
  have hword₀ : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^(L+1) : ℕ) ≤ (L+1)*2^(L+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hh : ((2^(L+1) : ℕ) : ℤ) ≤
      (((L+1)*2^(L+1) : ℕ) : ℤ)).trans hword
  have hpow : (2^L : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpowZ : ((2^L : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast hpow : ((2^L : ℕ) : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ)).trans hword₀
  have hcardle := Finset.card_le_card hU
  have hcardDiff := Finset.card_sdiff_of_subset hU
  have hcard : (Q.card : ℤ)-(U.card : ℤ) = ((Q \ U).card : ℤ) := by omega
  have hmask := subsetMask_sdiff_int Q U hU
  have hmaskBound : (subsetMask (Q \ U) : ℤ) < ((2^L : ℕ) : ℤ) := by
    exact_mod_cast (subsetMask_isMask (Q \ U)).1
  have hmaskNonneg : (0 : ℤ) ≤ subsetMask (Q \ U) := Int.natCast_nonneg _
  have hr := subsetRank_lt hflags
  have haddr (j : ℕ) (hj : j ≤ L) : LightStageLookup.readAddr cut base j (Q \ U) < work := by
    have hm := Nat.mul_le_mul_right (downsetCap L cut) (Nat.succ_le_succ hj)
    unfold LightStageLookup.readAddr
    simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at hm hdata
    omega
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((Q \ U).card : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcard,LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcard,LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hcard,LightMaskMinimum.time,LightStageLookup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (subsetMask (Q \ U) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmask,LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hmask,LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hmask,LightMaskMinimum.time,LightStageLookup.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.iteLast
    (T := LightMaskMinimum.time L+20)
    (Q := fun σ => ∃ (j : ℕ), j ≤ L ∧
      σ.loc = frame (setLocal (setLocal (setLocal
        [L,cut,Q.card,subsetMask Q,U.card,subsetMask U,base,work]
        8 ((Q \ U).card : ℤ)) 9 (subsetMask (Q \ U) : ℤ)) 10 (j : ℤ)) ∧
      Kept μ σ.mem work ∧
      σ.mem (LightStageLookup.readAddr cut base j (Q \ U)) =
        SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight)
    ?zero ?nonzero (by (focus
                         try have := Std.space_le (by assumption)
                         try have := Std.const_le (by assumption)
                         simp [Limits.Addr, abs_le, -abs_mul] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskMinimum.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskMinimum.time] <;> first | omega | (ring_nf; omega)))))
    ?after (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega))))
  case zero =>
    intro hz
    have hz' : subsetMask U = 0 := by exact_mod_cast (by simpa using hz : (subsetMask U : ℤ) = 0)
    have hUempty := (subsetMask_eq_zero_iff U).mp hz'
    have hread : μ (LightStageLookup.readAddr cut base L (Q \ U)) =
        SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight := by
      have hh := LightBoxStages.stored_box_lookup hstored le_rfl (Q \ U) hflags
      simpa [LightStageLookup.readAddr,LightBoxStages.stageBase,SparseBoxes.queryFree,hUempty] using hh
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskMinimum.time,LightStageLookup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨L,le_rfl,rfl,SameOn.refl,hread⟩
  case nonzero =>
    intro hz
    have hUpos : U.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      apply hz
      simp [he,subsetMask_empty]
    have hm := LightMaskMinimum.meets (d := d+1) (μ := μ) (work := work)
      hMinimum C.powers hErase U hUpos
      hw (by omega) hword₀ (by omega)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hm _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hm) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskMinimum.time,LightStageLookup.time] <;> omega)
      on_goal -1 => (rintro smallest μ₁ ⟨hsmallest,hminKept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    refine ⟨(U.min' hUpos).val,Nat.le_of_lt (U.min' hUpos).isLt,?_,hminKept,?_⟩
    · simp only [hsmallest]
    · have hh := LightBoxStages.stored_query_box hstored Q U hUpos hflags
      exact (hminKept _ (haddr _ (Nat.le_of_lt (U.min' hUpos).isLt))).trans hh
  case after =>
    rintro σ ⟨j,hj,hloc,hkept,hread⟩
    rcases σ with ⟨loc,μ'⟩
    simp only at hloc hkept hread
    subst loc
    have hc := LightStageLookup.meets (d := d+1) hLookup hSize hAddress C hOffset
      (Q \ U) (SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight)
      hw hcut hdata hspace hword hflags hj hread (by omega)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskMinimum.time,LightStageLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskMinimum.time,LightStageLookup.time] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hres,hnewKept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    exact ⟨hres,hkept.trans hnewKept⟩

def program : Program :=
  [body 1 2,LightMaskMinimum.body 8 11,LightStageLookup.body 3 4,
    LightDownsetSize.body 5 10,LightDownsetAddress.body 5 10,
    LightSubsetSetup.body 6 8 9,buildBody 7 12,fillBody,powTableBody,
    rankBody 9,LightSubsetOffset.body,LightMaskErase.body 11,rowBody 13,LightArray.linearBody]

theorem program_procs : LightSubsetSetup.Procs program 5 6 7 12 13 8 9 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut base work d : ℕ}
    (Q U : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hU : U ⊆ Q) (hflags : (Q \ U).card ≤ cut)
    (hstored : LightBoxStages.StoredThrough μ base cut weight L)
    (hd : d+L+6 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,Q.card,subsetMask Q,U.card,subsetMask U,base,work] μ (time L)
      (fun r μ' => r = SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight ∧
        Kept μ μ' work) :=
  meets rfl rfl rfl rfl rfl program_procs rfl rfl Q U weight hw hcut hdata hspace hword
    hU hflags hstored hd

theorem time_bound (L : ℕ) : time L ≤ 3500*(L+1)^2 := by
  have hm := LightMaskMinimum.time_bound L
  have hl := LightStageLookup.time_bound L
  have hp : 1 ≤ (L+1)^2 := Nat.one_le_pow' 2 L
  unfold time
  omega

end ThreeSum.LightQueryBox
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


