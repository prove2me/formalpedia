-- Prove2me | Definitions.hex_80.hex_b4.Def_WSubmissionWeightedGlobalLightTernaryColoredInitializationProof
-- name    : WSubmissionWeightedGlobalLightTernaryColoredInitializationProof
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:49:03.732803+00:00
-- url     : https://prove2.me/theorems/80b49efd-3f3f-5b55-b240-66dcd68dc125
-- title:
--   W module Submission.Weighted.Global.LightTernaryColoredInitializationProof
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_b1.hex_c9.Def_WSubmissionWeightedGlobalLightTernaryColoredSolver
import Definitions.hex_36.hex_a2.Def_WSubmissionWeightedGlobalLightTernaryColorPreparationProof
import Definitions.hex_ee.hex_6a.Def_WSubmissionWeightedGlobalTernaryArenaHeaderAgreement
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ae.hex_c2.Def_WSubmissionThreeSumApspLangLibSqrt
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.LightWeightedGlobalColoredInitializationProof
open Light WeightedGlobalArenaLayout LightWeightedGlobalColoredSolver
attribute [local simp] frame_setLocal
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

@[local simp] private theorem read_setLocal (xs : List ℤ) (x y : ℕ) (z : ℤ) :
    (setLocal xs x z)[y]?.getD 0=if y=x then z else xs[y]?.getD 0 :=
  frame_setLocal xs x z y

/-- The literal initialization prefix of the nonempty driver branch. -/
def initChunk (p R F : ℕ) (tail : Stmt) : Stmt :=
  .set 6 (H 13) ;;
  .call 52 (arenaArgs p R F) 15 ;;
  .set 7 (M (v 6 +' k 1) -' M (v 6)) ;;
  .set 8 (A 2) ;; .set 9 (A 3) ;; .set 10 (A 1) ;; .set 11 (A 13) ;;
  .call 54 [v 1,H 16,H 9,v 8,v 8 +' k 48] 15 ;; tail

theorem body_eq (pPost m F p alpha2 alphaRank localQ R a b scaleBase L : ℕ) :
    body pPost m F p alpha2 alphaRank localQ R a b scaleBase L=
      (.call 50 [v 0,v 1,v 2,v 3,v 4] 5 ;;
      .ite (v 5 =' k 0) (.set 0 (k 0))
      (initChunk p R F (
        .call 249 (loopArgs m F p alpha2 alphaRank localQ R a b scaleBase) 12 ;;
        .set 13 (k L *' H 15) ;;
        .set 14 (k 2 *' v 13) ;;
        .call pPost postArgs 0))) := rfl

def values (n U af Bmatrix nB Cmatrix nC Omatrix nO positions menu J p R F q : ℕ) : List ℤ :=
  [n+U,af,Bmatrix,nB,Cmatrix,nC,Omatrix,nO,positions,Bmatrix,Cmatrix,menu,J,p,R,F,q,0,0,0,0,0,0]

def budgetValues (K bDigit n J nO : ℕ) : List ℤ :=
  [1,1,1,((n*n : ℕ) : ℤ),((n*n : ℕ) : ℤ),LightTernaryInitialBudgets.initial K bDigit n J nO]

def budgetedValues (xs : List ℤ) (K bDigit n J nO : ℕ) : List ℤ :=
  List.ofFn (fun (i : Fin 48) => if (41 : ℕ) ≤ i.val ∧ i.val < 47 then
    (budgetValues K bDigit n J nO).getD (i.val-41) 0 else xs.getD i.val 0)

theorem budgeted_segment {μ ν : ℕ→ℤ} {seed constants K bDigit n J nO : ℕ}
    {xs : List ℤ} (hlen : xs.length=48) (H : Seg μ seed xs)
    (HB : Seg ν (seed+41) (budgetValues K bDigit n J nO))
    (HK : ∀x,(x<seed+41 ∨seed+47≤x)→(x<constants∨constants+3≤x)→ν x=μ x)
    (hconstants : seed+48≤constants) :
    Seg ν seed (budgetedValues xs K bDigit n J nO) := by
  intro i hi
  have hii : i<48 := by simpa only [budgetedValues,List.length_ofFn] using hi
  simp only [budgetedValues,List.getElem_ofFn]
  split_ifs with hb
  · have hj : i-41<(budgetValues K bDigit n J nO).length := by
      simp only [budgetValues,List.length_cons,List.length_nil] ; omega
    have hh:=HB.getD hj 0
    rw [show seed+i=seed+41+(i-41) by omega]
    exact hh
  · rw [HK _ (by omega) (Or.inl (by omega))]
    exact (H.getD (by omega) 0)

theorem template_call {lim : Limits} {radix D E K bDigit a b scaleBase p R F U af q depth : ℕ}
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ)
    (inputs : List ℤ) (hlen : inputs.length=23) (μ : ℕ→ℤ)
    (hU : inputs.getD 0 0=(U:ℤ)) (hFree : inputs.getD 1 0=(af:ℤ))
    (hq : inputs.getD 16 0=(q:ℤ)) (hw : (lim.space:ℤ)≤lim.word)
    (hend : finish af (capacity D E U)≤lim.space)
    (hUW : (U:ℤ)+1≤lim.word) (hEW : (E:ℤ)≤lim.word)
    (hqC : q*q≤capacity D E U) (hd : depth<lim.depth) :
    Meets lim (libraries radix D E K bDigit a b scaleBase p R F raws words maps xl yl zl xr yr zr)
      52 depth inputs μ (LightWeightedGlobalArenaTemplate.time E)
      (fun r ν=>r=(af:ℤ) ∧
        Seg ν (addr af (capacity D E U) 0) (LightWeightedGlobalArenaTemplate.hostValues (frame inputs) af (capacity D E U)) ∧
        Seg ν (addr af (capacity D E U) 2) (LightWeightedGlobalArenaTemplate.seedValues (frame inputs) af (capacity D E U)) ∧
        Kept μ ν af) := by
  have ht:=ReportingHostRelocation.meets
    (LightWeightedGlobalArenaTemplate.program_meets inputs hlen μ hU hFree hq hw hend hUW hEW hqC hd)
    (LightWeightedGlobalColorPreparation.program radix)
  have hh:=ht.append ((LightTernaryInitialBudgets.program K bDigit a b scaleBase).map
    (ReportingHostRelocation.relocate 53)++
    (LightWeightedGlobalPrefixLoop.program p R F K raws words maps xl yl zl xr yr zr).map
      (ReportingHostRelocation.relocate 55))
  convert hh using 1
  all_goals try simp only [libraries,ReportingHostRelocation.program,budgetLibrary_length]
  all_goals try simp only [budgetLibrary,ReportingHostRelocation.program,prepArena_length]
  all_goals try simp only [prepArena,ReportingHostRelocation.program,LightWeightedGlobalColorPreparation.program_length,List.append_assoc]

theorem budgets_call {lim : Limits} {radix D E K bDigit a b scaleBase p R F n J nO seed constants depth : ℕ}
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ)
    (μ : ℕ→ℤ) (hn : 1≤n) (hbDigit : 1≤bDigit) (hw : (lim.space:ℤ)≤lim.word)
    (hseed : seed+47≤constants) (hspace : constants+3≤lim.space)
    (hword : (LightTernaryInitialBudgets.word K bDigit a b scaleBase n J nO:ℤ)≤lim.word)
    (hd : depth<lim.depth) :
    Meets lim (libraries radix D E K bDigit a b scaleBase p R F raws words maps xl yl zl xr yr zr)
      54 depth [n,J,nO,seed,constants] μ (LightTernaryInitialBudgets.time K)
      (fun r ν=>r=(LightTernaryInitialBudgets.initial K bDigit n J nO:ℤ) ∧
        Seg ν (seed+41) (budgetValues K bDigit n J nO) ∧
        Seg ν constants [(a:ℤ),b,scaleBase] ∧
        ∀x,(x<seed+41∨seed+47≤x)→(x<constants∨constants+3≤x)→ν x=μ x) := by
  have hb:=ReportingHostRelocation.meets
    (LightTernaryInitialBudgets.program_meets μ hn hbDigit hw hseed hspace hword hd)
    (prepArena radix D E)
  have hh:=hb.append ((LightWeightedGlobalPrefixLoop.program p R F K raws words maps xl yl zl xr yr zr).map
    (ReportingHostRelocation.relocate 55))
  convert hh using 1
  all_goals try simp only [libraries,ReportingHostRelocation.program,budgetLibrary_length]
  all_goals try simp only [budgetLibrary,ReportingHostRelocation.program,prepArena_length,List.append_assoc]
  all_goals rfl

def time (E K : ℕ) : ℕ :=LightWeightedGlobalArenaTemplate.time E+LightTernaryInitialBudgets.time K+2000

/-- Concrete output of both initialization calls, before the actual prefix
initializer copies the seed template into the live header. -/
structure Initialized (D E K bDigit a b scaleBase n U af q J nO : ℕ)
    (xs : List ℤ) (startLoc loc initial ν : ℕ→ℤ) : Prop where
  nread : loc 1=(n:ℤ)
  arena : loc 6=(af:ℤ)
  capacity : loc 7=(WeightedGlobalArenaLayout.capacity D E (n+U):ℤ)
  seedTemplate : loc 8=(addr af (WeightedGlobalArenaLayout.capacity D E (n+U)) 2:ℤ)
  liveSeed : loc 9=(addr af (WeightedGlobalArenaLayout.capacity D E (n+U)) 3:ℤ)
  liveHost : loc 10=(addr af (WeightedGlobalArenaLayout.capacity D E (n+U)) 1:ℤ)
  prefixFree : loc 11=(addr af (WeightedGlobalArenaLayout.capacity D E (n+U)) 13:ℤ)
  header : loc 5=startLoc 5
  host : Seg ν (addr af (WeightedGlobalArenaLayout.capacity D E (n+U)) 0)
    (LightWeightedGlobalArenaTemplate.hostValues (frame xs) af (WeightedGlobalArenaLayout.capacity D E (n+U)))
  seed : Seg ν (addr af (WeightedGlobalArenaLayout.capacity D E (n+U)) 2)
    (budgetedValues (LightWeightedGlobalArenaTemplate.seedValues (frame xs) af (WeightedGlobalArenaLayout.capacity D E (n+U))) K bDigit n J nO)
  constants : Seg ν (addr af (WeightedGlobalArenaLayout.capacity D E (n+U)) 2+48) [(a:ℤ),b,scaleBase]
  kept : Kept initial ν af

def runtimeValues (n p R F : ℕ) (h : ℕ→ℕ) : List ℤ :=
  values n (h 14) (h 13) (h 6) (h 3) (h 7) (h 5) (h 8) (h 9) (h 10)
    (h 18) (h 16) p R F (h 17)

/-- Both libraries are physically executed; the continuation receives the
templates and the six actual budgets computed from n, J and nO. -/
theorem ends_then {lim : Limits} {radix D E K bDigit a b scaleBase p R F n header depth tailTime : ℕ}
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ)
    (suffix : Program) (locals : List ℤ) (μ : ℕ→ℤ) (h : ℕ→ℕ)
    (h1 : frame locals 1=(n:ℤ)) (h5 : frame locals 5=(header:ℤ))
    (hread : ∀i<19,μ (header+i)=(h i:ℤ)) (hHeader : header+19≤h 13)
    (hn : 1≤n) (hbDigit : 1≤bDigit) (hw : (lim.space:ℤ)≤lim.word)
    (hend : finish (h 13) (capacity D E (n+h 14))≤lim.space)
    (hUW : ((n+h 14:ℕ):ℤ)+1≤lim.word) (hEW : (E:ℤ)≤lim.word)
    (hqC : h 17*h 17≤capacity D E (n+h 14))
    (hconstants : p+R+F≤capacity D E (n+h 14))
    (hword : (LightTernaryInitialBudgets.word K bDigit a b scaleBase n (h 16) (h 9):ℤ)≤lim.word)
    (hd : depth+1<lim.depth) (tail : Stmt) (Q : State→Prop)
    (next : ∀σ,Initialized D E K bDigit a b scaleBase n (h 14) (h 13) (h 17) (h 16) (h 9)
      (runtimeValues n p R F h) (frame locals) σ.loc μ σ.mem→
      Ends lim (libraries radix D E K bDigit a b scaleBase p R F raws words maps xl yl zl xr yr zr++suffix)
        depth tail σ tailTime Q) :
    Ends lim (libraries radix D E K bDigit a b scaleBase p R F raws words maps xl yl zl xr yr zr++suffix)
      depth (initChunk p R F tail) ⟨frame locals,μ⟩ (time E K+tailTime) Q := by
  change locals[1]?.getD 0=(n:ℤ) at h1
  change locals[5]?.getD 0=(header:ℤ) at h5
  let af:=h 13
  let C:=capacity D E (n+h 14)
  let xs:=runtimeValues n p R F h
  have endArena : af+67*C≤lim.space := hend
  have hCmin : 256≤C:=capacity_pos D E (n+h 14)
  have hCspace : C≤lim.space:=by change af+67*C≤lim.space at hend;omega
  have hCword : (C:ℤ)≤lim.word := (Int.ofNat_le.mpr hCspace).trans hw
  have haf : af+1<lim.space :=by change af+67*C≤lim.space at hend;omega
  have hHspace : header+19≤lim.space:=by dsimp only [af] at haf;omega
  have hp : (p:ℤ)≤lim.word:=by dsimp only [C] at hCword;omega
  have hR : (R:ℤ)≤lim.word:=by dsimp only [C] at hCword;omega
  have hF : (F:ℤ)≤lim.word:=by dsimp only [C] at hCword;omega
  have htc := (template_call (K:=K) (bDigit:=bDigit) (a:=a) (b:=b) (scaleBase:=scaleBase)
    (p:=p) (R:=R) (F:=F) (D:=D) (E:=E) (radix:=radix)
    raws words maps xl yl zl xr yr zr xs rfl μ rfl rfl rfl hw hend hUW hEW hqC hd).append suffix
  have readI (i : ℤ) (hi : 0 ≤ i) (hj : i < 19) :
      μ ((header:ℤ)+i).toNat=(h i.toNat:ℤ) := by
    rw [show ((header:ℤ)+i).toNat=header+i.toNat by omega]
    exact hread _ (by omega)
  unfold initChunk time H arenaArgs A
  simp only [H]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (af) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, H,h5,readI,af] <;> first | omega | (ring_nf; omega)) | omega | (simp [H,h5,readI,af] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, H,h5,readI,af] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (htc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (htc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, arenaArgs,H,h1,h5,readI,xs,runtimeValues,values,af] <;> first | omega | (ring_nf; omega)) | omega | (simp [arenaArgs,H,h1,h5,readI,xs,runtimeValues,values,af] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, arenaArgs,H,h1,h5,readI,xs,runtimeValues,values,af] <;> omega)
    on_goal -1 => (rintro rt μt ⟨hrt,host,seed,keep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have ht (i : ℕ) (hi : i<19) : μt (header+i)=(h i:ℤ) :=
    (keep _ (by dsimp only [af];omega)).trans (hread i hi)
  have readIT (i : ℤ) (hi : 0 ≤ i) (hj : i < 19) :
      μt ((header:ℤ)+i).toNat=(h i.toNat:ℤ) := by
    rw [show ((header:ℤ)+i).toNat=header+i.toNat by omega]
    exact ht _ (by omega)
  have hzero := host.getD (i:=0) (by simp [LightWeightedGlobalArenaTemplate.hostValues]) 0
  have hone := host.getD (i:=1) (by simp [LightWeightedGlobalArenaTemplate.hostValues]) 0
  simp only [addr,Nat.zero_mul,Nat.add_zero,LightWeightedGlobalArenaTemplate.hostValues,
    LightWeightedGlobalArenaTemplate.hostFields,List.map_cons,List.map_nil,List.getD_cons_zero,
    List.getD_cons_succ,LightWeightedGlobalArenaTemplate.value] at hzero hone
  have hprod (s : ℕ) (hs : s≤67) : s*C≤lim.space := by
    change af+67*C≤lim.space at hend
    nlinarith
  have haddr (s : ℕ) (hs : s≤67) : af+s*C≤lim.space := by
    change af+67*C≤lim.space at hend
    nlinarith
  have hpWord (s : ℕ) (hs : s≤67) : ((s*C:ℕ):ℤ)≤lim.word:=
    (Int.ofNat_le.mpr (hprod s hs)).trans hw
  have haWord (s : ℕ) (hs : s≤67) : ((af+s*C:ℕ):ℤ)≤lim.word:=
    (Int.ofNat_le.mpr (haddr s hs)).trans hw
  have afAddress (i : ℤ) (hi : 0 ≤ i) : ((af:ℤ)+i).toNat=af+i.toNat := by omega
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (C) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, afAddress,hzero,hone,addr,af,C] <;> first | omega | (ring_nf; omega)) | omega | (simp [afAddress,hzero,hone,addr,af,C] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, afAddress,hzero,hone,addr,af,C] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (addr af C 2) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, A,addr,hpWord 2 (by decide),haWord 2 (by decide)] <;> first | omega | (ring_nf; omega)) | omega | (simp [A,addr,hpWord 2 (by decide),haWord 2 (by decide)] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, A,addr,hpWord 2 (by decide),haWord 2 (by decide)] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (addr af C 3) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, A,addr,hpWord 3 (by decide),haWord 3 (by decide)] <;> first | omega | (ring_nf; omega)) | omega | (simp [A,addr,hpWord 3 (by decide),haWord 3 (by decide)] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, A,addr,hpWord 3 (by decide),haWord 3 (by decide)] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (addr af C 1) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, A,addr,hpWord 1 (by decide),haWord 1 (by decide)] <;> first | omega | (ring_nf; omega)) | omega | (simp [A,addr,hpWord 1 (by decide),haWord 1 (by decide)] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, A,addr,hpWord 1 (by decide),haWord 1 (by decide)] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (addr af C 13) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, A,addr,hpWord 13 (by decide),haWord 13 (by decide)] <;> first | omega | (ring_nf; omega)) | omega | (simp [A,addr,hpWord 13 (by decide),haWord 13 (by decide)] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, A,addr,hpWord 13 (by decide),haWord 13 (by decide)] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hbSpace : addr af C 2+48+3≤lim.space:=by
    have hh:=region_space (free:=af) (C:=C) (len:=51) (slot:=2)
      (by decide : 2<slots) (show 51≤C by omega) hend
    omega
  have hb := (budgets_call (radix:=radix) (D:=D) (E:=E) (p:=p) (R:=R) (F:=F)
    raws words maps xl yl zl xr yr zr μt hn hbDigit hw
    (show addr af C 2+47≤addr af C 2+48 by omega) hbSpace hword hd).append suffix
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hb) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, H,h1,h5,readIT] <;> first | omega | (ring_nf; omega)) | omega | (simp [H,h1,h5,readIT] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, H,h1,h5,readIT] <;> omega)
    on_goal -1 => (rintro rb ν ⟨hrb,budgets,constants,bkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hhost : Seg ν (addr af C 0) (LightWeightedGlobalArenaTemplate.hostValues (frame xs) af C) := by
    intro i hi
    have hii : i<106:=by simpa [LightWeightedGlobalArenaTemplate.hostValues] using hi
    rw [bkeep _ (Or.inl (by unfold addr;omega)) (Or.inl (by unfold addr;omega))]
    exact host i hi
  have hseed := budgeted_segment (seed:=addr af C 2) (constants:=addr af C 2+48)
    (by simp [LightWeightedGlobalArenaTemplate.seedValues]) seed budgets bkeep (le_refl _)
  have hkeep : Kept μ ν af := by
    intro x hx
    exact (bkeep x (Or.inl (by unfold addr;omega)) (Or.inl (by unfold addr;omega))).trans (keep x hx)
  refine Ends.mono (next _ ?_) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))) (fun _ h=>h)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hhost,hseed,constants,hkeep⟩
  all_goals simp [State.loc,frame_setLocal,h1,af,C]

end ThreeSum.LightWeightedGlobalColoredInitializationProof
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


