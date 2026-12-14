-- Prove2me | Definitions.hex_0a.hex_11.Def_WSubmissionWeightedGlobalLightTernaryPrefixHeader
-- name    : WSubmissionWeightedGlobalLightTernaryPrefixHeader
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:54:26.257064+00:00
-- url     : https://prove2.me/theorems/0a119aea-6fba-5822-b581-977f819adfd3
-- title:
--   W module Submission.Weighted.Global.LightTernaryPrefixHeader
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_dd.hex_cc.Def_WSubmissionWeightedGlobalLightTernaryPrefixLoop
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

namespace ThreeSum.LightWeightedGlobalPrefixHeader
open Light
open LightWeightedGlobalPrefixLoop
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

def patch (base : ℕ) (loc : ℕ→ ℤ) : (ℕ→ ℤ)→ List (ℕ×ℕ)→ (ℕ→ ℤ)
  | μ,[]=>μ
  | μ,(i,r)::xs=>patch base loc (Function.update μ (base+i) (loc r)) xs

theorem stores_ends {lim : Limits} {P : Program} {d base : ℕ}
    (fs : List (ℕ×ℕ)) (loc μ : ℕ→ ℤ)
    (hbase : loc 1=(base:ℤ)) (hw : (lim.space:ℤ)≤lim.word)
    (hspace : base+106≤lim.space)
    (hgood : ∀ ir∈fs, ir.1<106 ∧ |loc ir.2|≤lim.word) :
    Ends lim P d (stores fs) ⟨loc,μ⟩ (10*fs.length)
      (fun σ=>σ.loc=loc ∧ σ.mem=patch base loc μ fs) := by
  induction fs generalizing μ with
  | nil => exact Ends.skip ⟨rfl,rfl⟩
  | cons ir fs ih =>
    obtain ⟨hi,hr⟩:=hgood ir (by simp)
    have ha : base+ir.1<lim.space :=by omega
    have haZ : (base:ℤ)+(ir.1:ℤ)≤lim.word :=by exact_mod_cast (Int.ofNat_le.mpr ha.le).trans hw
    have ha0 : (0:ℤ)≤(base:ℤ)+(ir.1:ℤ) :=by positivity
    have haa : lim.Addr ((base:ℤ)+(ir.1:ℤ)) :=by constructor; positivity; exact_mod_cast ha
    simp only [stores,List.length_cons]
    refine Ends.seq 10 (10*fs.length) ?_ (by omega)
    refine Ends.storeLast ?_ (hs:=by (focus
                                       try have := Std.space_le (by assumption)
                                       try have := Std.const_le (by assumption)
                                       simp [Limits.Addr, abs_le, -abs_mul, hbase] <;> omega)) (hT:=by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    have hn : ((base:ℤ)+(ir.1:ℤ)).toNat=base+ir.1 :=by omega
    simpa only [v,k,Expr.val,Op.eval,hbase,hn,patch] using
      ih (Function.update μ (base+ir.1) (loc ir.2)) (fun ir hir=>hgood ir (by simp [hir]))

theorem patch_outside (base : ℕ) (loc μ : ℕ→ ℤ) (fs : List (ℕ×ℕ))
    (hgood : ∀ ir∈fs, ir.1<106) : SameOutside μ (patch base loc μ fs) base 106 :=by
  induction fs generalizing μ with
  | nil=>exact SameOutside.refl
  | cons ir fs ih=>
    intro x hx
    have hh:=ih (Function.update μ (base+ir.1) (loc ir.2)) (fun ir hir=>hgood ir (by simp [hir])) x hx
    have hn : x≠base+ir.1 :=by have hf:=hgood ir (by simp); omega
    exact hh.trans (Function.update_of_ne hn _ _)

theorem patch_read_same (base : ℕ) (loc μ : ℕ→ ℤ) (fs : List (ℕ×ℕ)) (i : ℕ)
    (hn : ∀ ir∈fs, ir.1≠i) : patch base loc μ fs (base+i)=μ (base+i) :=by
  induction fs generalizing μ with
  | nil=>rfl
  | cons ir fs ih=>
    rw [patch,ih _ (fun ir hir=>hn ir (by simp [hir]))]
    exact Function.update_of_ne (by have hh:=hn ir (by simp); omega) _ _

theorem patch_read_written (base : ℕ) (loc μ : ℕ→ ℤ) (fs : List (ℕ×ℕ))
    (hn : (fs.map Prod.fst).Nodup) (ir : ℕ×ℕ) (hir : ir∈fs) :
    patch base loc μ fs (base+ir.1)=loc ir.2 :=by
  induction fs generalizing μ with
  | nil=>simp at hir
  | cons f fs ih=>
    have hh : f.1∉fs.map Prod.fst ∧ (fs.map Prod.fst).Nodup :=by simpa using hn
    rcases List.mem_cons.mp hir with he|hir
    · subst ir
      rw [patch,patch_read_same]
      · simp
      · intro g hg he
        exact hh.1 (List.mem_map.mpr ⟨g,hg,he⟩)
    · exact ih (Function.update μ (base+f.1) (loc f.2)) hh.2 hir

theorem headerWrites_good : ∀ir∈headerWrites, ir.1<106 ∧ ir.2<30 := by decide
theorem headerWrites_nodup : (headerWrites.map Prod.fst).Nodup :=by decide


def args (template live hdr s m p power alpha2 alphaRank localQ radix J : ℕ) : List ℤ :=
  [template,live,hdr,s,m,p,power,alpha2,alphaRank,localQ,radix,J]

def locals (N T L groups nb bank powers s p power alpha2 alphaRank localQ radix Fbase Gbase : ℕ) : List ℤ :=
  [N,T,L,groups,nb,bank,powers,power*p,alpha2*s,2^(alpha2*s),alphaRank*s,
    (N+1)*nb,N*nb,(3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s)),(((3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s))-T-1:ℕ):ℤ),
    LightTernaryRepeatWord.value localQ radix s,Fbase+N*nb,Gbase+N*nb]

def time (s alpha2 : ℕ) : ℕ := LightNatPower.time (alpha2*s)+LightTernaryRepeatWord.time s+5000

/-- Header values are read from the executed prefix setup. All remaining
premises are address separation and bounds on arithmetic actually executed. -/
theorem meets {lim : Limits} {P : Program}
    {main template live hdr s m p power alpha2 alphaRank localQ radix J
      N T L groups nb bank powers Fbase Gbase d : ℕ}
    (hmain : P[main]?=some headerBody)
    (hcopy : P[189]?=some copyBody) (hpow : P[180]?=some LightNatPower.body)
    (hrepeat : P[190]?=some LightTernaryRepeatWord.body)
    (μ : ℕ→ ℤ) (hw : (lim.space:ℤ)≤lim.word)
    (htemplate : template+106≤live) (hlive : live+106≤hdr)
    (hhdr : hdr+8≤lim.space) (hd : d<lim.depth)
    (hread : Seg μ hdr [N,T,L,groups,nb,bank,powers,s])
    (hF : μ (template+99)=(Fbase:ℤ)) (hG : μ (template+100)=(Gbase:ℤ))
    (hD : T+3413539902549447179746663≤(3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s))) (hN1 : (N:ℤ)+1≤lim.word)
    (hfits : ∀x∈(args template live hdr s m p power alpha2 alphaRank localQ radix J++
      locals N T L groups nb bank powers s p power alpha2 alphaRank localQ radix Fbase Gbase),
      |x|≤lim.word)
    (hpower : ∀i≤alpha2*s, ((2^i:ℕ):ℤ)≤lim.word)
    (hquery : ∀i≤s, (LightTernaryRepeatWord.value localQ radix i:ℤ)≤lim.word) :
    Meets lim P main d (args template live hdr s m p power alpha2 alphaRank localQ radix J)
      μ (time s alpha2)
      (fun r ν=>r=((power*p:ℕ):ℤ) ∧ ∃ μ₀ ret,
        (∀i<106, μ₀ (live+i)=μ (template+i)) ∧ SameOutside μ μ₀ live 106 ∧
        ν=Function.update (patch live
          (frame (args template live hdr s m p power alpha2 alphaRank localQ radix J++
            locals N T L groups nb bank powers s p power alpha2 alphaRank localQ radix Fbase Gbase++[ret]))
          μ₀ headerWrites) (live+104) 0) :=by
  have hbound (x : ℤ) (hx : x∈args template live hdr s m p power alpha2 alphaRank localQ radix J++
      locals N T L groups nb bank powers s p power alpha2 alphaRank localQ radix Fbase Gbase) :
      |x|≤lim.word :=hfits x hx
  have hwN : ((N:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((N:ℕ):ℤ) (by simp [args,locals]))
  have hwT : ((T:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((T:ℕ):ℤ) (by simp [args,locals]))
  have hwL : ((L:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((L:ℕ):ℤ) (by simp [args,locals]))
  have hwgroups : ((groups:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((groups:ℕ):ℤ) (by simp [args,locals]))
  have hwnb : ((nb:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((nb:ℕ):ℤ) (by simp [args,locals]))
  have hwbank : ((bank:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((bank:ℕ):ℤ) (by simp [args,locals]))
  have hwpowers : ((powers:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((powers:ℕ):ℤ) (by simp [args,locals]))
  have hwprod : ((power*p:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((power*p:ℕ):ℤ) (by simp [args,locals]))
  have hwexp : ((alpha2*s:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((alpha2*s:ℕ):ℤ) (by simp [args,locals]))
  have hwfactor : ((2^(alpha2*s):ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((2^(alpha2*s):ℕ):ℤ) (by simp [args,locals]))
  have hwrank : ((alphaRank*s:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((alphaRank*s:ℕ):ℤ) (by simp [args,locals]))
  have hwstride : (((N+1)*nb:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound (((N+1)*nb:ℕ):ℤ) (by simp [args,locals]))
  have hwtail : ((N*nb:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((N*nb:ℕ):ℤ) (by simp [args,locals]))
  have hwqrank : (((3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s)):ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound (((3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s)):ℕ):ℤ) (by simp [args,locals]))
  have hwD : (((3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s))-T-1:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound (((3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s))-T-1:ℕ):ℤ) (by simp [args,locals]))
  have hwQ : ((LightTernaryRepeatWord.value localQ radix s:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((LightTernaryRepeatWord.value localQ radix s:ℕ):ℤ) (by simp [args,locals]))
  have hwFbv : ((Fbase+N*nb:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((Fbase+N*nb:ℕ):ℤ) (by simp [args,locals]))
  have hwGbv : ((Gbase+N*nb:ℕ):ℤ)≤lim.word := (le_abs_self _).trans (hbound ((Gbase+N*nb:ℕ):ℤ) (by simp [args,locals]))
  have hS : (s:ℤ)≤lim.word :=(le_abs_self _).trans (hbound s (by simp [args]))
  have hQlocal : (localQ:ℤ)≤lim.word :=(le_abs_self _).trans (hbound localQ (by simp [args]))
  have hRadix : (radix:ℤ)≤lim.word :=(le_abs_self _).trans (hbound radix (by simp [args]))
  have h2 : (3413539902549447179746663:ℤ)≤lim.word := by
    have hc : 3413539902549447179746663≤(3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s)) := by omega
    exact (Int.ofNat_le.mpr hc).trans hwqrank
  have hProd0 : (0:ℤ)≤(power:ℤ)*(p:ℤ) :=by positivity
  have hExp0 : (0:ℤ)≤(alpha2:ℤ)*(s:ℤ) :=by positivity
  have hRank0 : (0:ℤ)≤(alphaRank:ℤ)*(s:ℤ) :=by positivity
  have hStride0 : (0:ℤ)≤((N:ℤ)+1)*(nb:ℤ) :=by positivity
  have hTail0 : (0:ℤ)≤(N:ℤ)*(nb:ℤ) :=by positivity
  have hQrank0 : (0:ℤ)≤(3411048638174217874777508*((alphaRank:ℤ)*(s:ℤ))+7473793125687914907468*((alpha2:ℤ)*(s:ℤ))) :=by positivity
  have hDsub : ((3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s))-T-1:ℕ) = (3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s))-T-1 :=rfl
  have hDcast : (((3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s))-T-1:ℕ):ℤ)=(3411048638174217874777508*((alphaRank:ℤ)*(s:ℤ))+7473793125687914907468*((alpha2:ℤ)*(s:ℤ)))-(T:ℤ)-1 :=by omega
  have hD0 : (0:ℤ)≤(3411048638174217874777508*((alphaRank:ℤ)*(s:ℤ))+7473793125687914907468*((alpha2:ℤ)*(s:ℤ)))-(T:ℤ)-1 :=by nlinarith [Int.natCast_nonneg ((3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s))-T-1)]
  have hDfirst : (3411048638174217874777508*((alphaRank:ℤ)*(s:ℤ))+7473793125687914907468*((alpha2:ℤ)*(s:ℤ)))-(T:ℤ)≤lim.word :=by
    have hz : (0:ℤ)≤(T:ℤ) :=by positivity
    try simp only [Nat.cast_mul,Nat.cast_ofNat] at hwqrank
    omega
  push_cast at hwprod hwexp hwrank hwstride hwtail hwqrank hwFbv hwGbv
  have hc:=copy_meets (μ:=μ) (d:=d+1) (src:=template) (dst:=live) (n:=106) hcopy hw
    (by omega) (by omega) (Or.inl htemplate)
  apply Meets.of_body hmain
  unfold headerBody time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    on_goal -1 => (rintro ret μ₀ ⟨hcopied,hkept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hr (i : ℕ) (hi : i<8) : μ₀ (hdr+i)=μ (hdr+i) :=hkept _ (Or.inr (by omega))
  have ha (i : ℕ) : ((hdr:ℤ)+(i:ℤ)).toNat=hdr+i :=by omega
  have hrN : μ₀ (hdr+0)=(N:ℤ) := by rw [hr 0 (by decide)]; simpa using hread 0 (by simp)
  have ha0 : ((hdr:ℤ)+0).toNat=hdr+0 :=by omega
  simp only [Nat.add_zero] at hrN
  have hrT : μ₀ (hdr+1)=(T:ℤ) := by rw [hr 1 (by decide)]; simpa using hread 1 (by simp)
  have ha1 : ((hdr:ℤ)+1).toNat=hdr+1 :=by omega
  have hrL : μ₀ (hdr+2)=(L:ℤ) := by rw [hr 2 (by decide)]; simpa using hread 2 (by simp)
  have ha2 : ((hdr:ℤ)+2).toNat=hdr+2 :=by omega
  have hrgroups : μ₀ (hdr+3)=(groups:ℤ) := by rw [hr 3 (by decide)]; simpa using hread 3 (by simp)
  have ha3 : ((hdr:ℤ)+3).toNat=hdr+3 :=by omega
  have hrnb : μ₀ (hdr+4)=(nb:ℤ) := by rw [hr 4 (by decide)]; simpa using hread 4 (by simp)
  have ha4 : ((hdr:ℤ)+4).toNat=hdr+4 :=by omega
  have hrbank : μ₀ (hdr+5)=(bank:ℤ) := by rw [hr 5 (by decide)]; simpa using hread 5 (by simp)
  have ha5 : ((hdr:ℤ)+5).toNat=hdr+5 :=by omega
  have hrpowers : μ₀ (hdr+6)=(powers:ℤ) := by rw [hr 6 (by decide)]; simpa using hread 6 (by simp)
  have ha6 : ((hdr:ℤ)+6).toNat=hdr+6 :=by omega
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (N:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrN,ha0,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrN,ha0,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrN,ha0,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (T:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrT,ha1,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrT,ha1,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrT,ha1,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (L:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrL,ha2,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrL,ha2,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrL,ha2,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (groups:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrgroups,ha3,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrgroups,ha3,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrgroups,ha3,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (nb:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrnb,ha4,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrnb,ha4,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrnb,ha4,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (bank:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrbank,ha5,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrbank,ha5,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrbank,ha5,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (powers:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrpowers,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrpowers,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrpowers,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (power*p:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (alpha2*s:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightNatPower.meets (d:=d+1) hpow μ₀ hwexp hpower _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightNatPower.meets (d:=d+1) hpow μ₀ hwexp hpower) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    on_goal -1 => (rintro factor μ₁ ⟨hfactor,hμ₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (alphaRank*s:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((N+1)*nb:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (N*nb:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s)):ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((3411048638174217874777508*(alphaRank*s)+7473793125687914907468*(alpha2*s))-T-1:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hDcast,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hDcast,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hDcast,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightTernaryRepeatWord.meets (d:=d+1) hrepeat μ₀ hQlocal hRadix hS hquery _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightTernaryRepeatWord.meets (d:=d+1) hrepeat μ₀ hQlocal hRadix hS hquery) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    on_goal -1 => (rintro query μ₂ ⟨hqueryResult,hμ₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  have hrf : μ₀ (template+99)=(Fbase:ℤ) :=(hkept _ (Or.inl (by omega))).trans hF
  have hrg : μ₀ (template+100)=(Gbase:ℤ) :=(hkept _ (Or.inl (by omega))).trans hG
  have hat99 : ((template:ℤ)+99).toNat=template+99 :=by omega
  have hat100 : ((template:ℤ)+100).toNat=template+100 :=by omega
  have hF0 : (0:ℤ)≤(Fbase:ℤ)+(N:ℤ)*(nb:ℤ) :=by positivity
  have hG0 : (0:ℤ)≤(Gbase:ℤ)+(N:ℤ)*(nb:ℤ) :=by positivity
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (Fbase+N*nb:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrf,hat99,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrf,hat99,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrf,hat99,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (Gbase+N*nb:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrg,hat100,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrg,hat100,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hrN,hrT,hrL,hrgroups,hrnb,hrbank,hrpowers,ha0,ha1,ha2,ha3,ha4,ha5,ha6,hrg,hat100,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  let loc:=frame (args template live hdr s m p power alpha2 alphaRank localQ radix J++
    locals N T L groups nb bank powers s p power alpha2 alphaRank localQ radix Fbase Gbase++[ret])
  have hlocBase : loc 1=(live:ℤ) :=by simp [loc,args,locals]
  have hlocFit : ∀ir∈headerWrites, ir.1<106 ∧ |loc ir.2|≤lim.word :=by
    intro ir hir
    obtain ⟨hi,hr⟩:=headerWrites_good ir hir
    refine ⟨hi,?_⟩
    apply hfits
    have hlen : ir.2<(args template live hdr s m p power alpha2 alphaRank localQ radix J++
      locals N T L groups nb bank powers s p power alpha2 alphaRank localQ radix Fbase Gbase).length :=by simpa [args,locals] using hr
    change (args template live hdr s m p power alpha2 alphaRank localQ radix J++
      locals N T L groups nb bank powers s p power alpha2 alphaRank localQ radix Fbase Gbase++[ret]).getD ir.2 0∈_
    rw [List.getD_append _ _ _ _ hlen,List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen
  subst factor
  subst query
  simp only [args,locals,setLocal] at ⊢
  change Ends _ _ _ _ ⟨loc,μ₀⟩ _ _
  refine Ends.pieceThen (stores_ends headerWrites loc μ₀ hlocBase hw (by omega) hlocFit) ?_
    (hT:=by norm_num [headerWrites]; (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  rintro ⟨loc₁,ν⟩ ⟨hloc₁,hν⟩
  dsimp only at hloc₁
  subst loc₁
  dsimp only at hν
  subst ν
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (live+104) (0:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, loc,args,locals,headerWrites,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [loc,args,locals,headerWrites,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, loc,args,locals,headerWrites,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (power*p:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, loc,args,locals,headerWrites,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [loc,args,locals,headerWrites,LightNatPower.time,LightTernaryRepeatWord.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, loc,args,locals,headerWrites,LightNatPower.time,LightTernaryRepeatWord.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,μ₀,ret,hcopied,hkept,rfl⟩

end ThreeSum.LightWeightedGlobalPrefixHeader
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


