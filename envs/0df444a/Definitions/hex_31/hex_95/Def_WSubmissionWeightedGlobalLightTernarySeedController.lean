-- Prove2me | Definitions.hex_31.hex_95.Def_WSubmissionWeightedGlobalLightTernarySeedController
-- name    : WSubmissionWeightedGlobalLightTernarySeedController
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T11:00:14.120479+00:00
-- url     : https://prove2.me/theorems/3195bed7-ab03-5113-b421-905ba7f8c05b
-- title:
--   W module Submission.Weighted.Global.LightTernarySeedController
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_d4.hex_89.Def_WSubmissionWeightedGlobalLightTernarySeedScore
import Definitions.hex_9f.hex_0e.Def_WSubmissionThreeSumLightTernaryRowSelector
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Exhaust the actual q² seed menu, select from the computed flags and
three score arrays, reconstruct the selected candidate's actual keys, and
extend only the physical digit-coordinate span. -/
noncomputable section
namespace ThreeSum.LightWeightedGlobalSeedController
open Light
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def seedArgs (seed : Expr) : List Expr :=
  [v 0,seed,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,
    v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,
    v 30,v 31,v 32,v 33,v 34,v 35,v 36,v 37,v 38,v 39]

/-- First40 arguments are SeedScore's common configuration (slot1 ignored).
Slots40--47 are seedCount,dB,dC,dPaired,targetB,targetC,targetPaired,newSpan.
Zero means no seed passed the three actual integer tests; a positive result
is selectedOrdinal+1, and the new key arrays and digit span are committed. -/
def body : Stmt :=
  .for 48 (v 40) (.call LightWeightedGlobalSeedScore.entry (seedArgs (v 48)) 49) ;;
  .call (LightWeightedGlobalSeedScore.entry+1) [v 35,v 36,v 37,v 38,v 40,v 41,v 42,v 43,v 44,v 45,v 46] 50 ;;
  .ite (k 0 <' v 50)
    (.set 51 (v 50 -' k 1) ;;
      .call LightWeightedGlobalSeedScore.entry (seedArgs (v 51)) 49 ;;
      .call 1 [v 3,v 4,v 0 +' v 51 *' (v 2 +' k 2),v 47,v 2,v 5] 52)
    .skip ;;
  .set 0 (v 50)

def program (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) : Program :=
  LightWeightedGlobalSeedScore.program p R S K raws words maps xl yl zl xr yr zr++
    [LightTernaryRowSelector.body,body]

def time (seedCount seedTime spanTime : ℕ) : ℕ :=
  (seedCount+1)*(seedTime+200)+LightTernaryRowSelector.time seedCount+spanTime+1000

def entry : ℕ := LightWeightedGlobalSeedScore.entry+2

@[simp] theorem program_length (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) :
    (program p R S K raws words maps xl yl zl xr yr zr).length=179 := by
  simp [program]

def args (base : List ℤ) (seedCount dB dC dP tB tC tP newSpan : ℕ) : List ℤ :=
  base++[(seedCount : ℤ),dB,dC,dP,tB,tC,tP,newSpan]

def Inv (argv : List ℤ) (I : ℕ → (ℕ → ℤ) → Prop) (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame (argv++[(i : ℤ),r]),ν⟩ ∧ I i ν

/-- The seed loop calls the concrete SeedScore program for every menu entry.
Its final selection calls the actual integer RowSelector, reconstructs the
chosen seed by calling the same score program, and executes the real span
extension. The predicates are memory invariants between these checked calls. -/
theorem program_meets {lim : Limits}
    {menu J catalog catalogRows p power Bmatrix Bold Bnew nB Cmatrix Cold Cnew nC
      Omatrix Oold Onew nO positions wanted work hashWork hist header leftTagged rightTagged
      leftWeights rightWeights tensor countOutput quadScratch quadPowers potentialColumns
      potentialPowers flags scoreB scoreC scorePaired prefixLength R S K d
      n U dB dC dP tB tC tP newSpan seedTime spanTime : ℕ}
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ)
    (μ : ℕ → ℤ) (flag fB fC fP : ℕ → ℤ)
    (I : ℕ → (ℕ → ℤ) → Prop) (Ready Final : (ℕ → ℤ) → Prop)
    (hw : (lim.space : ℤ)≤lim.word)
    (hFlags : flags+n≤lim.space) (hBs : scoreB+n≤lim.space)
    (hCs : scoreC+n≤lim.space) (hPs : scorePaired+n≤lim.space)
    (hWord : (LightTernaryRowSelector.word n U dB dC dP tB tC tP : ℤ)≤lim.word)
    (hLen : J+2≤lim.space)
    (hRow : menu+(LightTernaryRowSelector.pick
      (LightTernaryRowSelector.Good flag fB fC fP dB dC dP tB tC tP) n-1)*(J+2)≤lim.space)
    (hd : d<lim.depth) (hstart : I 0 μ)
    (hstep : ∀ i<n, ∀ ν, I i ν →
      Meets lim (LightWeightedGlobalSeedScore.program p R S K raws words maps xl yl zl xr yr zr)
        LightWeightedGlobalSeedScore.entry (d+1)
        (LightWeightedGlobalSeedScore.args menu i J catalog catalogRows p power Bmatrix Bold Bnew nB
          Cmatrix Cold Cnew nC Omatrix Oold Onew nO positions wanted work hashWork hist header
          leftTagged rightTagged leftWeights rightWeights tensor countOutput quadScratch quadPowers
          potentialColumns potentialPowers flags scoreB scoreC scorePaired prefixLength)
        ν seedTime (fun _ ξ => I (i+1) ξ))
    (hread : ∀ ν, I n ν →
      (∀ i<n, ν (flags+i)=flag i ∧ |flag i|≤1) ∧
      (∀ i<n, ν (scoreB+i)=fB i ∧ |fB i|≤U) ∧
      (∀ i<n, ν (scoreC+i)=fC i ∧ |fC i|≤U) ∧
      (∀ i<n, ν (scorePaired+i)=fP i ∧ |fP i|≤U))
    (hexist : ∃ i<n, LightTernaryRowSelector.Good flag fB fC fP dB dC dP tB tC tP i)
    (hselected : ∀ ν, I n ν →
      Meets lim (LightWeightedGlobalSeedScore.program p R S K raws words maps xl yl zl xr yr zr)
        LightWeightedGlobalSeedScore.entry (d+1)
        (LightWeightedGlobalSeedScore.args menu (LightTernaryRowSelector.pick
          (LightTernaryRowSelector.Good flag fB fC fP dB dC dP tB tC tP) n-1)
          J catalog catalogRows p power Bmatrix Bold Bnew nB Cmatrix Cold Cnew nC
          Omatrix Oold Onew nO positions wanted work hashWork hist header leftTagged rightTagged
          leftWeights rightWeights tensor countOutput quadScratch quadPowers potentialColumns
          potentialPowers flags scoreB scoreC scorePaired prefixLength)
        ν seedTime (fun _ ξ => Ready ξ))
    (hspan : ∀ ν, Ready ν → Meets lim LightStoredSpan.program 1 (d+1)
      [catalog,catalogRows,menu+(LightTernaryRowSelector.pick
        (LightTernaryRowSelector.Good flag fB fC fP dB dC dP tB tC tP) n-1)*(J+2),newSpan,J,p]
      ν spanTime (fun _ ξ => Final ξ)) :
    Meets lim (program p R S K raws words maps xl yl zl xr yr zr) entry d
      (args (LightWeightedGlobalSeedScore.args menu 0 J catalog catalogRows p power Bmatrix Bold Bnew nB
        Cmatrix Cold Cnew nC Omatrix Oold Onew nO positions wanted work hashWork hist header
        leftTagged rightTagged leftWeights rightWeights tensor countOutput quadScratch quadPowers
        potentialColumns potentialPowers flags scoreB scoreC scorePaired prefixLength)
        n dB dC dP tB tC tP newSpan) μ (time n seedTime spanTime)
      (fun r ν => r=(LightTernaryRowSelector.pick
        (LightTernaryRowSelector.Good flag fB fC fP dB dC dP tB tC tP) n : ℤ) ∧ Final ν) := by
  let good := LightTernaryRowSelector.Good flag fB fC fP dB dC dP tB tC tP
  let chosen := LightTernaryRowSelector.pick good n
  let argv := args (LightWeightedGlobalSeedScore.args menu 0 J catalog catalogRows p power Bmatrix Bold Bnew nB
    Cmatrix Cold Cnew nC Omatrix Oold Onew nO positions wanted work hashWork hist header
    leftTagged rightTagged leftWeights rightWeights tensor countOutput quadScratch quadPowers
    potentialColumns potentialPowers flags scoreB scoreC scorePaired prefixLength)
      n dB dC dP tB tC tP newSpan
  have hcpos : 0<chosen := (LightTernaryRowSelector.pick_pos_iff good n).mpr hexist
  have hcle : chosen≤n := LightTernaryRowSelector.pick_le good n
  have hchosenExpand : LightTernaryRowSelector.pick
      (LightTernaryRowSelector.Good flag fB fC fP dB dC dP tB tC tP) n=chosen := rfl
  have hnWord : (n : ℤ)≤lim.word := by omega
  have hcWord : (chosen : ℤ)≤lim.word := by omega
  have hRow' : menu+(chosen-1)*(J+2)≤lim.space := hRow
  have hrowWord : ((menu+(chosen-1)*(J+2) : ℕ) : ℤ)≤lim.word := (Int.ofNat_le.mpr hRow).trans hw
  have hprodWord : ((chosen-1 : ℕ) : ℤ)*((J : ℤ)+2)≤lim.word := by
    have hprod : (chosen-1)*(J+2)≤lim.space := by omega
    exact_mod_cast (Int.ofNat_le.mpr hprod).trans hw
  have hprodNonneg : 0≤((chosen-1 : ℕ) : ℤ)*((J : ℤ)+2) := by positivity
  have hprodNonnegFull : 0≤((LightTernaryRowSelector.pick
      (LightTernaryRowSelector.Good flag fB fC fP dB dC dP tB tC tP) n-1 : ℕ) : ℤ)*((J : ℤ)+2) := by positivity
  have hprodWordFull : ((LightTernaryRowSelector.pick
      (LightTernaryRowSelector.Good flag fB fC fP dB dC dP tB tC tP) n-1 : ℕ) : ℤ)*((J : ℤ)+2)≤lim.word := by
    simpa only [chosen,good] using hprodWord
  have hrowWordFull : (menu : ℤ)+((LightTernaryRowSelector.pick
      (LightTernaryRowSelector.Good flag fB fC fP dB dC dP tB tC tP) n-1 : ℕ) : ℤ)*((J : ℤ)+2)≤lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr hRow).trans hw
  have hrowIntWord : (menu : ℤ)+((chosen-1 : ℕ) : ℤ)*((J : ℤ)+2)≤lim.word := by exact_mod_cast hrowWord
  have hlenWord : ((J : ℤ)+2)≤lim.word := by exact_mod_cast (Int.ofNat_le.mpr hLen).trans hw
  have hmain : (program p R S K raws words maps xl yl zl xr yr zr)[entry]?=some body := by
    simp only [entry,LightWeightedGlobalSeedScore.entry,program,Nat.reduceAdd]
    rw [List.getElem?_append_right (by simp)]
    simp
  apply Meets.of_body hmain
  change Ends _ _ _ _ ⟨frame argv,μ⟩ _ _
  unfold body time
  refine Ends.pieceThen (Ends.for (T := n*(seedTime+100)+50)
    (Q := Inv argv I n) (Inv argv I) n (seedTime+80)
    ?start ?round ?done ?bound) ?after (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ,?_,hstart⟩
    simp only [update_frame_setLocal]
    congr 1
    simp only [argv,args,LightWeightedGlobalSeedScore.args,setLocal]
    exact (frame_append_zeros _ 1).symm
  case round =>
    rintro i _ hi _ ⟨ret,ν,rfl,hI⟩
    have hcall := (hstep i hi ν hI).append [LightTernaryRowSelector.body,body]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argv,args,LightWeightedGlobalSeedScore.args,seedArgs,LightWeightedGlobalSeedScore.entry] <;> first | omega | (ring_nf; omega)) | omega | (simp [argv,args,LightWeightedGlobalSeedScore.args,seedArgs,LightWeightedGlobalSeedScore.entry] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, argv,args,LightWeightedGlobalSeedScore.args,seedArgs,LightWeightedGlobalSeedScore.entry] <;> omega)
      on_goal -1 => (rintro r ξ hnext <;> try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp [argv,args,LightWeightedGlobalSeedScore.args,setLocal],r,ξ,?_,hnext⟩
    simp [argv,args,LightWeightedGlobalSeedScore.args,update_frame_setLocal]
  case done => intro σ _ hI; exact hI
  case bound => rintro i _ hi _ ⟨ret,ν,rfl,hI⟩; (focus
                                                  try have := Std.space_le (by assumption)
                                                  try have := Std.const_le (by assumption)
                                                  simp [Limits.Addr, abs_le, -abs_mul, argv,args,LightWeightedGlobalSeedScore.args] <;> omega)
  case after =>
    rintro σ ⟨ret,ν,rfl,hI⟩
    obtain ⟨hflag,hb,hc,hp⟩ := hread ν hI
    have hsel := (LightTernaryRowSelector.meets (d := d+1)
      (by rfl : (program p R S K raws words maps xl yl zl xr yr zr)[177]?=
        some LightTernaryRowSelector.body)
      ν flag fB fC fP hw hFlags hBs hCs hPs hflag hb hc hp hWord)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hsel _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hsel) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argv,args,LightWeightedGlobalSeedScore.args,LightWeightedGlobalSeedScore.entry,chosen,good] <;> first | omega | (ring_nf; omega)) | omega | (simp [argv,args,LightWeightedGlobalSeedScore.args,LightWeightedGlobalSeedScore.entry,chosen,good] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, argv,args,LightWeightedGlobalSeedScore.args,LightWeightedGlobalSeedScore.entry,chosen,good] <;> omega)
      on_goal -1 => (rintro picked ξ ⟨hpicked,hξ⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst ξ
    have hpositive : (0 : ℤ)<picked := by rw [hpicked]; exact_mod_cast hcpos
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((0 : ℤ)<picked) (fun hyes => ?_) (fun hno => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argv,args,LightWeightedGlobalSeedScore.args] <;> first | omega | (ring_nf; omega)) | omega | (simp [argv,args,LightWeightedGlobalSeedScore.args] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, argv,args,LightWeightedGlobalSeedScore.args] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (chosen-1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argv,args,LightWeightedGlobalSeedScore.args,chosen,good,hpicked] <;> first | omega | (ring_nf; omega)) | omega | (simp [argv,args,LightWeightedGlobalSeedScore.args,chosen,good,hpicked] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, argv,args,LightWeightedGlobalSeedScore.args,chosen,good,hpicked] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      have hs := (hselected ν hI).append [LightTernaryRowSelector.body,body]
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argv,args,LightWeightedGlobalSeedScore.args,seedArgs,LightWeightedGlobalSeedScore.entry,chosen,good] <;> first | omega | (ring_nf; omega)) | omega | (simp [argv,args,LightWeightedGlobalSeedScore.args,seedArgs,LightWeightedGlobalSeedScore.entry,chosen,good] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => omega
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, argv,args,LightWeightedGlobalSeedScore.args,seedArgs,LightWeightedGlobalSeedScore.entry,chosen,good] <;> omega)
        on_goal -1 => (rintro r ξ hr <;> try with_unfolding_none refine Ends.skip ?_))
      have hsp := LightWeightedGlobalSeedScore.lift_span p R S K raws words maps xl yl zl xr yr zr (hspan ξ hr)
      have hsp' := hsp.append [LightTernaryRowSelector.body,body]
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        first | refine Ends.callToThen (hsp' _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hsp') ?_ ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argv,args,LightWeightedGlobalSeedScore.args,seedArgs,chosen,good] <;> first | omega | (ring_nf; omega)) | omega | (simp [argv,args,LightWeightedGlobalSeedScore.args,seedArgs,chosen,good] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => omega
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, argv,args,LightWeightedGlobalSeedScore.args,seedArgs,chosen,good] <;> omega)
        on_goal -1 => (rintro r ζ hfinal <;> try with_unfolding_none refine Ends.skip ?_))
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (chosen) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argv,args,LightWeightedGlobalSeedScore.args,seedArgs,chosen,good,hpicked] <;> first | omega | (ring_nf; omega)) | omega | (simp [argv,args,LightWeightedGlobalSeedScore.args,seedArgs,chosen,good,hpicked] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, argv,args,LightWeightedGlobalSeedScore.args,seedArgs,chosen,good,hpicked] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [argv,args,LightWeightedGlobalSeedScore.args,setLocal,chosen,good],hfinal⟩
    · exact (hno hpositive).elim

end ThreeSum.LightWeightedGlobalSeedController
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


