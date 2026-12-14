-- Prove2me | Definitions.hex_15.hex_6b.Def_WSubmissionThreeSumLightSourceGather
-- name    : WSubmissionThreeSumLightSourceGather
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:53:30.005953+00:00
-- url     : https://prove2.me/theorems/156bad5c-c1f7-5618-a5c8-5ff00c542069
-- title:
--   W module Submission.ThreeSum.LightSourceGather
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_99.hex_ac.Def_WSubmissionThreeSumBlockSourceEncoding
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Residue-indexed source lookup and independent trimming

Each endpoint is reduced by the global modulus and its original-input
histogram count is gathered. The already constructed independent endpoint
flag selects that count or zero. No search through the original inputs is
performed for individual subset masks.
-/

namespace ThreeSum.LightSourceGather

open Light

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def value (m : ℕ) (endpoint : ℕ → ℤ) (flag hist : ℕ → ℕ) (i : ℕ) : ℕ :=
  if flag i = 1 then hist (LightResidues.residue m 1 (endpoint i)) else 0

theorem value_le {m B : ℕ} (hm : 0 < m) (endpoint : ℕ → ℤ) (flag hist : ℕ → ℕ)
    (hhist : ∀ r < m, hist r ≤ B) (i : ℕ) : value m endpoint flag hist i ≤ B := by
  unfold value
  split
  · exact hhist _ (LightResidues.residue_lt hm 1 _)
  · omega

/-- Arguments: raw endpoints, independent flags, source histogram, output,
number of masks, global modulus, and reusable remainder scratch. -/
def body (pEmod : ℕ) : Stmt :=
  .for 7 (v 4) (
    .call pEmod [M (v 0 +' v 7),v 5,v 6] 8 ;;
    .ite (M (v 1 +' v 7) =' k 1)
      (.store (v 3 +' v 7) (M (v 2 +' v 8)))
      (.store (v 3 +' v 7) (k 0)))

def time (n U : ℕ) : ℕ := n*(LightResidues.residueBudget U+80)+6

def Inv (μ : ℕ → ℤ) (raw flags table dst n m work : ℕ)
    (endpoint : ℕ → ℤ) (flag hist : ℕ → ℕ) (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ), σ = ⟨frame [raw,flags,table,dst,n,m,work,i,r],ν⟩ ∧
    (∀ j < i, ν (dst+j) = (value m endpoint flag hist j : ℤ)) ∧
    KeptBut μ ν work dst n

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pEmod : ℕ}
    (hmain : P[pMain]? = some (body pEmod)) (hem : P[pEmod]? = some emodBody)
    {μ : ℕ → ℤ} {raw flags table dst n m work U B : ℕ}
    (endpoint : ℕ → ℤ) (flag hist : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) (hm : 0 < m)
    (hraw : raw+n ≤ dst) (hflags : flags+n ≤ dst) (htable : table+m ≤ dst)
    (hdst : dst+n ≤ work) (hspace : work+(Nat.log 2 (U+1)+2) ≤ lim.space)
    (hword : (4*U+4*m+16 : ℤ) ≤ lim.word) (hcountWord : (B : ℤ) ≤ lim.word)
    (hrawRead : ∀ i < n, μ (raw+i) = endpoint i)
    (hrawBound : ∀ i < n, |endpoint i| ≤ (U : ℤ))
    (hflagRead : ∀ i < n, μ (flags+i) = (flag i : ℤ))
    (hflagBound : ∀ i < n, flag i ≤ 1)
    (hhistRead : ∀ r < m, μ (table+r) = (hist r : ℤ))
    (hhistBound : ∀ r < m, hist r ≤ B) :
    Meets lim P pMain d [raw,flags,table,dst,n,m,work] μ (time n U)
      (fun _ ν => (∀ i < n, ν (dst+i) = (value m endpoint flag hist i : ℤ)) ∧
        KeptBut μ ν work dst n) := by
  have hpre : Emod.Pre lim m U work := ⟨hm,hw,hword,hspace⟩
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ raw flags table dst n m work endpoint flag hist) n
    (LightResidues.residueBudget U+72) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,fun _ _ => rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro j hj; omega
  case round =>
    rintro i _ hi _ ⟨r,ν,rfl,written,kept⟩
    have hread : ν (raw+i) = endpoint i :=
      (kept _ ⟨by omega,Or.inl (by omega)⟩).trans (hrawRead i hi)
    have hx := hrawBound i hi
    have hx' := abs_le.mp hx
    have hbudget := LightResidues.emodTime_le (p := m) hx
    unfold emodTime LightResidues.residueBudget at hbudget
    have hlog : Nat.log 2 (1+U) = Nat.log 2 (U+1) := by rw [Nat.add_comm]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (emod_meets (x := endpoint i) hem hpre hx _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (emod_meets (x := endpoint i) hem hpre hx) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread,LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)) | omega | (simp [hread,LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hread,LightResidues.residueBudget] <;> omega)
      on_goal -1 => (rintro q ν₁ ⟨hresult,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    have hcast := LightResidues.residue_cast hm 1 (endpoint i)
    simp only [one_mul] at hcast
    rw [← hcast] at hresult
    subst q
    have hkeyLt := LightResidues.residue_lt hm 1 (endpoint i)
    have hflag : ν₁ (flags+i) = (flag i : ℤ) :=
      (hkeep _ (by omega)).trans
        ((kept _ ⟨by omega,Or.inl (by omega)⟩).trans (hflagRead i hi))
    have hflagB := hflagBound i hi
    have hhist : ν₁ (table+LightResidues.residue m 1 (endpoint i)) =
        (hist (LightResidues.residue m 1 (endpoint i)) : ℤ) :=
      (hkeep _ (by omega)).trans
        ((kept _ ⟨by omega,Or.inl (by omega)⟩).trans (hhistRead _ hkeyLt))
    have hvalue : (hist (LightResidues.residue m 1 (endpoint i)) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hhistBound _ hkeyLt)).trans hcountWord
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((flag i : ℤ)=1) (fun hy => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hflag,LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)) | omega | (simp [hflag,LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hflag,LightResidues.residueBudget] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have he : flag i=1 := by exact_mod_cast hy
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (dst+i) (hist (LightResidues.residue m 1 (endpoint i)) : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhist,LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)) | omega | (simp [hhist,LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hhist,LightResidues.residueBudget] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(LightResidues.residue m 1 (endpoint i) : ℤ),
        Function.update ν₁ (dst+i) (hist (LightResidues.residue m 1 (endpoint i)) : ℕ),
        by simp [update_frame_setLocal],?_,?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [Function.update_of_ne (by omega)]
          exact (hkeep _ (by omega)).trans (written j hj)
        · simp [value,he]
      · intro a ⟨ha,hout⟩
        rw [Function.update_of_ne (by omega)]
        exact (hkeep a ha).trans (kept a ⟨ha,hout⟩)
    · have he : flag i≠1 := by exact_mod_cast hn
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (dst+i) (0 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightResidues.residueBudget] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(LightResidues.residue m 1 (endpoint i) : ℤ),
        Function.update ν₁ (dst+i) 0,by simp [update_frame_setLocal],?_,?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [Function.update_of_ne (by omega)]
          exact (hkeep _ (by omega)).trans (written j hj)
        · simp [value,he]
      · intro a ⟨ha,hout⟩
        rw [Function.update_of_ne (by omega)]
        exact (hkeep a ha).trans (kept a ⟨ha,hout⟩)
  case done =>
    rintro _ _ ⟨r,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r,ν,rfl,_,_⟩
    simp

def program : Program := [body 1,emodBody]

theorem program_meets
    {μ : ℕ → ℤ} {raw flags table dst n m work U B : ℕ}
    (endpoint : ℕ → ℤ) (flag hist : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) (hm : 0 < m)
    (hraw : raw+n ≤ dst) (hflags : flags+n ≤ dst) (htable : table+m ≤ dst)
    (hdst : dst+n ≤ work) (hspace : work+(Nat.log 2 (U+1)+2) ≤ lim.space)
    (hword : (4*U+4*m+16 : ℤ) ≤ lim.word) (hcountWord : (B : ℤ) ≤ lim.word)
    (hrawRead : ∀ i < n, μ (raw+i) = endpoint i)
    (hrawBound : ∀ i < n, |endpoint i| ≤ (U : ℤ))
    (hflagRead : ∀ i < n, μ (flags+i) = (flag i : ℤ))
    (hflagBound : ∀ i < n, flag i ≤ 1)
    (hhistRead : ∀ r < m, μ (table+r) = (hist r : ℤ))
    (hhistBound : ∀ r < m, hist r ≤ B) :
    Meets lim program 0 d [raw,flags,table,dst,n,m,work] μ (time n U)
      (fun _ ν => (∀ i < n, ν (dst+i) = (value m endpoint flag hist i : ℤ)) ∧
        KeptBut μ ν work dst n) := by
  exact meets rfl rfl endpoint flag hist hw hd hm hraw hflags htable hdst hspace
    hword hcountWord hrawRead hrawBound hflagRead hflagBound hhistRead hhistBound

theorem time_bound (n U : ℕ) : time n U ≤ 157*n*(Nat.log 2 (U+1)+1)+6 := by
  unfold time LightResidues.residueBudget
  nlinarith

end ThreeSum.LightSourceGather
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


