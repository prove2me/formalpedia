-- Prove2me | Definitions.hex_9d.hex_c4.Def_WSubmissionThreeSumLightExtensionFactorPredicate
-- name    : WSubmissionThreeSumLightExtensionFactorPredicate
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:18:29.527991+00:00
-- url     : https://prove2.me/theorems/9dc44abf-3a8f-517c-b081-e9eccce820ae
-- title:
--   W module Submission.ThreeSum.LightExtensionFactorPredicate
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_3e.hex_b0.Def_WSubmissionThreeSumLightExtensionFactorCheck
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightExtensionFactorPredicate
open Light
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
noncomputable local instance (Q : Prop) : Decidable Q := Classical.propDecidable Q

structure Layout where
  p : ℕ
  dim : ℕ
  degree : ℕ
  powers : ℕ
  target : ℕ
  left : ℕ
  right : ℕ

def header (C : Layout) : List ℤ := [C.p,C.dim,C.degree,C.powers,C.target,C.left,C.right]
def get (i : ℕ) : Expr := M (v 2 +' k i)

def body (pCore : ℕ) : Stmt :=
  .set 3 (M (get 3 +' get 2)) ;;
  .set 4 (M (get 3 +' get 1 -' get 2)) ;;
  .ite (v 0 <' v 3)
    (.ite (v 1 <' v 4)
      (.call pCore [v 0 +' v 3,v 1 +' v 4,get 0,get 1,get 2,get 3,get 4,get 5,get 6] 0)
      (.set 0 (k 0)))
    (.set 0 (k 0))

noncomputable def result (C : Layout) (f : ℕ → ℕ) (u v : ℕ) : ℤ :=
  if u<C.p^C.degree ∧ v<C.p^(C.dim-C.degree) then
    LightPolynomialProductCheck.flag C.p
      (LightExtensionFactorCheck.digits C.p (u+C.p^C.degree))
      (LightExtensionFactorCheck.digits C.p (v+C.p^(C.dim-C.degree))) f
      (C.degree+1) (C.dim-C.degree+1) (2*C.dim)
  else 0

def time (C : Layout) (u v : ℕ) : ℕ :=
  LightExtensionFactorCheck.time C.dim C.degree C.p (u+C.p^C.degree) (v+C.p^(C.dim-C.degree))+200

def word (C : Layout) (u v : ℕ) : ℕ :=
  LightExtensionFactorCheck.word C.dim C.degree C.p (u+C.p^C.degree) (v+C.p^(C.dim-C.degree))+100

theorem time_mono (C : Layout) {u v U V : ℕ} (hu : u≤U) (hv : v≤V) :
    time C u v≤time C U V := by
  unfold time LightExtensionFactorCheck.time LightCoefficientDecode.time LightRadixDigit.time
  gcongr

theorem word_mono (C : Layout) {u v U V : ℕ} (hu : u≤U) (hv : v≤V) :
    word C u v≤word C U V := by
  unfold word LightExtensionFactorCheck.word LightCoefficientDecode.word
  omega

structure Procs (P : Program) (main : ℕ) where
  core : ℕ
  mainBody : P[main]?=some (body core)
  coreProcs : LightExtensionFactorCheck.Procs P core

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem Procs.meets {main ctx u v : ℕ} (S : Procs P main) (C : Layout) (μ : ℕ → ℤ) (f : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤lim.word) (hd : depth+4<lim.depth)
    (hp : 1<C.p) (he : 0<C.degree) (hed : C.degree<C.dim)
    (H : Seg μ ctx (header C)) (hctx : ctx+7≤C.left)
    (hpow : C.powers+(2*C.dim+1)≤C.left)
    (htarget : C.target+2*C.dim≤C.left) (hleft : C.left+2*C.dim≤C.right)
    (hspace : C.right+2*C.dim≤lim.space)
    (hpowRead : ∀ i≤2*C.dim, μ (C.powers+i)=((C.p^i : ℕ) : ℤ))
    (hfRead : ∀ i<2*C.dim, μ (C.target+i)=(f i : ℤ))
    (hword : (word C u v : ℤ)≤lim.word) :
    Meets lim P main depth [u,v,ctx] μ (time C u v)
      (fun z ν => z=result C f u v ∧ Kept μ ν C.left) := by
  have h0 := H 0 (by simp [header])
  have h1 := H 1 (by simp [header])
  have h2 := H 2 (by simp [header])
  have h3 := H 3 (by simp [header])
  have h4 := H 4 (by simp [header])
  have h5 := H 5 (by simp [header])
  have h6 := H 6 (by simp [header])
  simp only [header,List.getElem_cons_zero,List.getElem_cons_succ,Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6
  have ha0 : ((ctx : ℤ)+0).toNat=ctx+0 := by omega
  have ha1 : ((ctx : ℤ)+1).toNat=ctx+1 := by omega
  have ha2 : ((ctx : ℤ)+2).toNat=ctx+2 := by omega
  have ha3 : ((ctx : ℤ)+3).toNat=ctx+3 := by omega
  have ha4 : ((ctx : ℤ)+4).toNat=ctx+4 := by omega
  have ha5 : ((ctx : ℤ)+5).toNat=ctx+5 := by omega
  have ha6 : ((ctx : ℤ)+6).toNat=ctx+6 := by omega
  have hpeAddr : ((C.powers : ℤ)+(C.degree : ℤ)).toNat=C.powers+C.degree := by omega
  have hpgAddr : ((C.powers : ℤ)+(C.dim : ℤ)-(C.degree : ℤ)).toNat=C.powers+(C.dim-C.degree) := by omega
  have hpe := hpowRead C.degree (by omega)
  have hpg := hpowRead (C.dim-C.degree) (by omega)
  have hwCore : (LightExtensionFactorCheck.word C.dim C.degree C.p (u+C.p^C.degree)
      (v+C.p^(C.dim-C.degree)) : ℤ)≤lim.word := by unfold word at hword; omega
  have hpowMax : ((C.p^(2*C.dim+1) : ℕ) : ℤ)≤lim.word := by
    unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore
    omega
  have hpeWord : ((C.p^C.degree : ℕ) : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))).trans hpowMax
  have hpgWord : ((C.p^(C.dim-C.degree) : ℕ) : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))).trans hpowMax
  have huWord : (u : ℤ)≤lim.word := by unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore; omega
  have hvWord : (v : ℤ)≤lim.word := by unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore; omega
  have hpWord : (C.p : ℤ)≤lim.word := by unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore; omega
  have hupWord : ((u+C.p^C.degree : ℕ) : ℤ)≤lim.word := by unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore; omega
  have hvpWord : ((v+C.p^(C.dim-C.degree) : ℕ) : ℤ)≤lim.word := by unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore; omega
  have hupInt : (u : ℤ)+(C.p : ℤ)^C.degree≤lim.word := by exact_mod_cast hupWord
  have hvpInt : (v : ℤ)+(C.p : ℤ)^(C.dim-C.degree)≤lim.word := by exact_mod_cast hvpWord
  have hpeIntNonneg : 0≤(C.p : ℤ)^C.degree := by positivity
  have hpgIntNonneg : 0≤(C.p : ℤ)^(C.dim-C.degree) := by positivity
  apply Meets.of_body S.mainBody
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (C.p^C.degree : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get,h0,h1,h2,h3,ha0,ha1,ha2,ha3,hpeAddr,hpe] <;> first | omega | (ring_nf; omega)) | omega | (simp [get,h0,h1,h2,h3,ha0,ha1,ha2,ha3,hpeAddr,hpe] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, get,h0,h1,h2,h3,ha0,ha1,ha2,ha3,hpeAddr,hpe] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (C.p^(C.dim-C.degree) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get,h0,h1,h2,h3,ha0,ha1,ha2,ha3,hpgAddr,hpg] <;> first | omega | (ring_nf; omega)) | omega | (simp [get,h0,h1,h2,h3,ha0,ha1,ha2,ha3,hpgAddr,hpg] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, get,h0,h1,h2,h3,ha0,ha1,ha2,ha3,hpgAddr,hpg] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.iteLast ?_ ?_ (by (focus
                                  try have := Std.space_le (by assumption)
                                  try have := Std.const_le (by assumption)
                                  simp [Limits.Addr, abs_le, -abs_mul] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get] <;> first | omega | (ring_nf; omega)) | omega | (simp [get] <;> first | omega | (ring_nf; omega))))
  · intro hu
    have hu' : u<C.p^C.degree := by exact_mod_cast (show (u : ℤ)<((C.p^C.degree : ℕ) : ℤ) from hu)
    refine Ends.iteLast ?_ ?_ (by (focus
                                    try have := Std.space_le (by assumption)
                                    try have := Std.const_le (by assumption)
                                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get] <;> first | omega | (ring_nf; omega)) | omega | (simp [get] <;> first | omega | (ring_nf; omega))))
    · intro hv
      have hv' : v<C.p^(C.dim-C.degree) := by exact_mod_cast (show (v : ℤ)<((C.p^(C.dim-C.degree) : ℕ) : ℤ) from hv)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        first | refine Ends.callToThen (S.coreProcs.meets (depth := depth+1) μ f hw (by omega) hp he hed hpow htarget hleft hspace hpowRead hfRead hwCore _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (S.coreProcs.meets (depth := depth+1) μ f hw (by omega) hp he hed hpow htarget hleft hspace hpowRead hfRead hwCore) ?_ ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get,hupInt,hvpInt,h0,h1,h2,h3,h4,h5,h6,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightExtensionFactorCheck.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [get,hupInt,hvpInt,h0,h1,h2,h3,h4,h5,h6,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightExtensionFactorCheck.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => omega
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, get,hupInt,hvpInt,h0,h1,h2,h3,h4,h5,h6,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightExtensionFactorCheck.time] <;> omega)
        on_goal -1 => (rintro z ν ⟨hz,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
      exact ⟨by simpa [result,hu',hv'] using hz,hkeep⟩
    · intro hv
      have hv' : ¬v<C.p^(C.dim-C.degree) := by exact_mod_cast (show ¬(v : ℤ)<((C.p^(C.dim-C.degree) : ℕ) : ℤ) from hv)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get] <;> first | omega | (ring_nf; omega)) | omega | (simp [get] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, get] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [result,hv'],SameOn.refl⟩
  · intro hu
    have hu' : ¬u<C.p^C.degree := by exact_mod_cast (show ¬(u : ℤ)<((C.p^C.degree : ℕ) : ℤ) from hu)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get] <;> first | omega | (ring_nf; omega)) | omega | (simp [get] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, get] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [result,hu'],SameOn.refl⟩

def program : Program :=
  [body 1,LightExtensionFactorCheck.body 2 5,LightCoefficientDecode.body 3,
    LightRadixDigit.body 4,LightSmallDivide.body,LightPolynomialProductCheck.body 6,
    LightPolynomialCoefficient.reducedBody 7 3,LightPolynomialCoefficient.body]

def procs : Procs program 0 where
  core := 1
  mainBody := rfl
  coreProcs := {
    decode := 2, check := 5, digit := 3, divide := 4, coefficient := 6, raw := 7,
    mainBody := rfl,decodeBody := rfl,checkBody := rfl,coefficientBody := rfl,
    rawBody := rfl,digitBody := rfl,divideBody := rfl }

end ThreeSum.LightExtensionFactorPredicate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


