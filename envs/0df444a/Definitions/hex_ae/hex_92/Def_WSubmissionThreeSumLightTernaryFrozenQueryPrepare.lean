-- Prove2me | Definitions.hex_ae.hex_92.Def_WSubmissionThreeSumLightTernaryFrozenQueryPrepare
-- name    : WSubmissionThreeSumLightTernaryFrozenQueryPrepare
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:05:06.442303+00:00
-- url     : https://prove2.me/theorems/ae9204d5-fb9f-5427-8831-4b52d393b924
-- title:
--   W module Submission.ThreeSum.LightTernaryFrozenQueryPrepare
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_e4.hex_d6.Def_WSubmissionThreeSumLightTernaryFrozenQueryBranches
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Actual coordinate preparation and recursive branch composition. -/
namespace ThreeSum.LightTernaryFrozenQuery
open Light ThreeSum.LightSubsetAddress
set_option maxHeartbeats 3000000

variable {lim : Limits} {P : Program}

def prepTime (N : ℕ) : ℕ :=
  LightTernaryCodes.digitTime (2*N)+LightTernaryCodes.zeroTime (2*N)+LightMaskErase.time (2*N)+300

theorem step_meets {pMain pSelf pLookup pDigit pZero pErase d branchTime : ℕ}
    (hmain : P[pMain]? = some (body pSelf pLookup pDigit pZero pErase))
    (hdigit : P[pDigit]? = some (LightTernaryCodes.digitBody pErase))
    (hzero : P[pZero]? = some (LightTernaryCodes.zeroBody pErase))
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    (N K rank cut m bankCodes bankCount bankValues nearCodes nearCount nearValues powers L : ℕ)
    (q : Fin 3) (value : ℤ) (μ : ℕ → ℤ)
    (hK : K < N) (hbank : cut < rank)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(2*N+1) ≤ lim.space)
    (hword : ((2^(2*N+1) : ℕ) : ℤ) ≤ lim.word)
    (hNword : 2*(N : ℤ)+3 ≤ lim.word)
    (hcutWord : (cut : ℤ)+1 ≤ lim.word)
    (hpowers : Powers μ powers (2*N)) (hm : m < 2^(2*N))
    (hargs : ∀ x ∈ inputs N (K+1) rank cut m bankCodes bankCount bankValues
      nearCodes nearCount nearValues powers L, |x| ≤ lim.word)
    (hq : LightTernaryCodes.digit (2*N) (2*(N-(K+1))) (2*(N-(K+1))+1) m=q.val)
    (hd : d+2*N+2 ≤ lim.depth)
    (hbranch : Ends lim P d (branches pSelf)
      ⟨frame (preparedInputs N K rank cut m bankCodes bankCount bankValues
        nearCodes nearCount nearValues powers L q
        (LightTernaryCodes.zeroCode (2*N) (2*(N-(K+1))) (2*(N-(K+1))+1) m)
        (LightTernaryCodes.oneCode (2*N) (2*(N-(K+1))+1) m)),μ⟩ branchTime
      (fun σ => σ.loc 0=value ∧ σ.mem=μ)) :
    Meets lim P pMain d (inputs N (K+1) rank cut m bankCodes bankCount bankValues
      nearCodes nearCount nearValues powers L) μ (prepTime N+branchTime)
      (fun v μ' => v=value ∧ μ'=μ) := by
  have ha (x : ℤ) (hx : x ∈ inputs N (K+1) rank cut m bankCodes bankCount bankValues
      nearCodes nearCount nearValues powers L) := abs_le.mp (hargs x hx)
  have hR := ha rank (by simp [inputs])
  have hT := ha cut (by simp [inputs])
  have hM := ha m (by simp [inputs])
  have hP := ha powers (by simp [inputs])
  have hkw := ha (K+1) (by simp [inputs])
  have hsub : (N : ℤ)-((K+1 : ℕ) : ℤ)=((N-(K+1) : ℕ) : ℤ) := by omega
  have hlow : 2*(N-(K+1))≤2*N := by omega
  have hhigh : 2*(N-(K+1))+1≤2*N := by omega
  have hdi := LightTernaryCodes.digit_meets (d := d+1) hdigit herase μ hw hspace hword
    hpowers hlow hhigh hm (by omega) (by omega)
  have hze := LightTernaryCodes.zero_meets (d := d+1) hzero herase μ hw hspace hword
    hpowers hlow hhigh hm (by omega)
  have her := LightMaskErase.meets herase μ hw hspace hword hpowers
    (2*N) (2*(N-(K+1))+1) m le_rfl hhigh hm (d+1) (by omega)
  apply Meets.of_body hmain
  unfold body inputs prepTime
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((rank : ℤ) ≤ (cut : ℤ)) (fun he => ?_) (fun hn => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · exfalso; omega
  · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen (((K+1 : ℕ) : ℤ)=0) (fun he => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · exfalso; omega
    · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (K : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        first | refine Ends.callToThen (hdi _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hdi) ?_ ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsub,LightTernaryCodes.digitTime,LightTernaryCodes.zeroTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hsub,LightTernaryCodes.digitTime,LightTernaryCodes.zeroTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => omega
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hsub,LightTernaryCodes.digitTime,LightTernaryCodes.zeroTime,LightMaskErase.time] <;> omega)
        on_goal -1 => (rintro vd μd ⟨hvd,hmd⟩ <;> try with_unfolding_none refine Ends.skip ?_))
      subst μd
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        first | refine Ends.callToThen (hze _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hze) ?_ ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsub,LightTernaryCodes.digitTime,LightTernaryCodes.zeroTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hsub,LightTernaryCodes.digitTime,LightTernaryCodes.zeroTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => omega
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hsub,LightTernaryCodes.digitTime,LightTernaryCodes.zeroTime,LightMaskErase.time] <;> omega)
        on_goal -1 => (rintro vz μz ⟨hvz,hmz⟩ <;> try with_unfolding_none refine Ends.skip ?_))
      subst μz
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        first | refine Ends.callToThen (her _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (her) ?_ ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsub,LightTernaryCodes.digitTime,LightTernaryCodes.zeroTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hsub,LightTernaryCodes.digitTime,LightTernaryCodes.zeroTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => omega
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hsub,LightTernaryCodes.digitTime,LightTernaryCodes.zeroTime,LightMaskErase.time] <;> omega)
        on_goal -1 => (rintro vo μo ⟨hvo,hmo⟩ <;> try with_unfolding_none refine Ends.skip ?_))
      subst μo
      subst vd vz vo
      refine Ends.seq branchTime 0 ?_ (by
        simp only [LightTernaryCodes.digitTime,LightTernaryCodes.zeroTime,LightMaskErase.time]
        (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
      simpa [branches,preparedInputs,inputs,LightTernaryCodes.oneCode,hq,setLocal] using
        (hbranch.mono le_rfl (fun σ hs => Ends.skip hs))

end ThreeSum.LightTernaryFrozenQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


