-- Prove2me | Definitions.hex_29.hex_8b.Def_WSubmissionThreeSumTernarySourceExecutionFactory
-- name    : WSubmissionThreeSumTernarySourceExecutionFactory
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:15:03.453598+00:00
-- url     : https://prove2.me/theorems/298b534b-adbd-5cbf-8b0a-1eb3c1b75a4e
-- title:
--   W module Submission.ThreeSum.TernarySourceExecutionFactory
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0d.hex_ed.Def_WSubmissionThreeSumLightTernarySourceCountHost
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Pure readiness certificates produce actual source execution receipts.
All certificates below are arithmetic, memory, or finite-model predicates;
none contains a machine-execution assumption. -/
noncomputable section
namespace ThreeSum.TernarySourceExecutionFactory
open Light LightSubsetAddress LightTernarySourceHost

structure Setup where
  xs : List ℤ
  ys : List ℤ
  zs : List ℤ
  base0 : ℕ
  dst0 : ℕ
  base1 : ℕ
  dst1 : ℕ
  base2 : ℕ
  dst2 : ℕ
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  U0 : ℕ
  U1 : ℕ
  U2 : ℕ
  J : ℕ
  src : ℕ
  NL : ℕ
  M : ℕ
  free : ℕ
  a : ℕ
  bank : ℕ
  powers : ℕ
  W : ℕ
  L : ℕ
  keyBase : ℕ
  valueBase : ℕ
  weightBase : ℕ
  weightU : ℕ
  factor : ℕ
  groups : ℕ
  U : ℕ
  input : ℕ→ℤ
  codes : ℕ→ℕ
  key : ℕ→ℕ
  group : ℕ→ℕ

def Setup.argv (S : Setup) : List ℤ :=
  LightTernarySourceCountHost.sourceArgs S.base0 S.dst0 S.base1 S.dst1 S.base2 S.dst2
    S.J S.p0 S.p1 S.p2 S.src S.NL S.M S.free S.a S.bank S.powers S.L
    S.keyBase S.valueBase S.weightBase S.factor S.groups

def Setup.records (S : Setup) : Finset (ℕ×ℕ) :=
  TernarySourceHostModel.records S.M S.NL (size S.xs S.J) S.input (dictionary S.xs S.p0 S.J)

def Setup.values {N : ℕ} (S : Setup) (enumeration : ℕ→TernaryJointType.TritWord N)
    (weight : ℕ→ℤ) (g : ℕ) (R : TernaryJointType.TritWord N) : ℤ :=
  TernaryConvolution.factorial R*TernarySourceHostModel.physical S.records enumeration
    S.key S.group weight g R

def Setup.runtime (S : Setup) : ℕ :=
  LightTernarySourceHost.time S.xs S.ys S.zs S.p0 S.J S.M S.NL S.U S.L S.bank S.groups S.input

structure Ready {N : ℕ} (S : Setup) (lim : Limits) (d : ℕ) (μ : ℕ→ℤ)
    (weight : ℕ→ℤ) (enumeration : ℕ→TernaryJointType.TritWord N) : Prop where
  hxy : S.ys.length=S.xs.length
  hxz : S.zs.length=S.xs.length
  hw : (lim.space : ℤ)≤lim.word
  hm : 0<S.xs.length
  hbase0 : S.base0+S.xs.length≤S.dst0
  hnext0 : LightRadixKeys.space S.dst0 S.xs.length S.J≤S.base1
  hbase1 : S.base1+S.xs.length≤S.dst1
  hnext1 : LightRadixKeys.space S.dst1 S.xs.length S.J≤S.base2
  hbase2 : S.base2+S.xs.length≤S.dst2
  hinitEnd : LightRadixKeys.space S.dst2 S.xs.length S.J≤S.free
  hsrc : S.src+S.NL≤S.base0
  hweights : S.weightBase+S.NL≤S.base0
  hbank : S.a+S.bank≤S.base0
  hpowerEnd : S.powers+(S.W+1)≤S.base0
  hkeyBase : LightWantedSetup.space S.free S.M S.input (dictionary S.xs S.p0 S.J)
      S.NL (size S.xs S.J) S.U 0 0≤S.keyBase
  hkeyEnd : S.keyBase+count S.xs S.p0 S.J S.M S.NL S.input≤S.valueBase
  hvalues : S.valueBase+S.groups*S.bank≤lim.space
  hb0 : ∀ x∈S.xs, |x|≤(S.U0 : ℤ)
  hb1 : ∀ x∈S.ys, |x|≤(S.U1 : ℤ)
  hb2 : ∀ x∈S.zs, |x|≤(S.U2 : ℤ)
  hw0 : (LightRadixKeys.word S.p0 S.U0 S.J : ℤ)≤lim.word
  hw1 : (LightRadixKeys.word S.p1 S.U1 S.J : ℤ)≤lim.word
  hw2 : (LightRadixKeys.word S.p2 S.U2 S.J : ℤ)≤lim.word
  hM : 0<S.M
  hjoinWord : (LightSourceResidues.word S.M S.M S.U 0 : ℤ)≤lim.word
  hlookupWord : ((S.bank+2^(S.W+1)+16 : ℕ) : ℤ)≤lim.word
  hgroupWord : ((S.groups*S.bank+1 : ℕ) : ℤ)≤lim.word
  hgroupSpace : S.groups*S.bank+1≤lim.space
  hfactor : (S.factor : ℤ)≤lim.word
  hweighted : (S.factor : ℤ)*(count S.xs S.p0 S.J S.M S.NL S.input*S.weightU : ℕ)≤lim.word
  hhistWord : ((count S.xs S.p0 S.J S.M S.NL S.input+1 : ℕ) : ℤ)*S.weightU≤lim.word
  hinput : ∀ i<S.NL, μ (S.src+i)=S.input i
  hinputBound : ∀ i<S.NL, |S.input i|≤(S.U : ℤ)
  hweightRead : ∀ i<S.NL, μ (S.weightBase+i)=weight i
  hweightBound : ∀ i<S.NL, |weight i|≤(S.weightU : ℤ)
  hglobal : S.U0*(S.p0+1)^S.J≤S.U
  hcodes : ∀ i<S.bank, μ (S.a+i)=(S.codes i : ℤ)
  hcodeBound : ∀ i<S.bank, S.codes i<2^S.W
  hpowers : Powers μ S.powers S.W
  hsorted : ∀ i k, i<k → k<S.bank → S.codes i<S.codes k
  hwordCode : ∀ j<size S.xs S.J, dictionary S.ys S.p1 S.J j=(S.codes (S.key j) : ℤ)
  hkey : ∀ j<size S.xs S.J, S.key j<S.bank
  hgroupCode : ∀ j<size S.xs S.J, dictionary S.zs S.p2 S.J j=(S.group j : ℤ)
  hgroup : ∀ j<size S.xs S.J, S.group j<S.groups
  hL : S.L≤S.W
  hn : S.bank<2^S.L
  hd : d+S.NL+S.L+S.J+8≤lim.depth
  hinjective : ∀ i j, i<S.bank → j<S.bank → enumeration i=enumeration j → i=j
  hfactorModel : ∀ pair∈S.records,
    (S.factor : ℤ)=TernaryConvolution.factorial (enumeration (S.key pair.2))

/-- This is an execution theorem for the literal SourceHost program, obtained
solely from its pure readiness certificate and the actual source kernels. -/
theorem Ready.run {N : ℕ} {S : Setup} {lim : Limits} {d : ℕ} {μ : ℕ→ℤ}
    {weight : ℕ→ℤ} {enumeration : ℕ→TernaryJointType.TritWord N}
    (H : Ready S lim d μ weight enumeration) :
    Meets lim (LightTernarySourceHost.program S.xs S.ys S.zs) 34 d S.argv μ S.runtime
      (fun _ ν => Kept μ ν S.base0 ∧ LightTernarySourceCountHost.BankReads
        ν S.valueBase S.groups S.bank (fun g r => S.values enumeration weight g (enumeration r))) := by
  have hs := LightTernarySourceHost.program_meets S.xs S.ys S.zs H.hxy H.hxz
    (base0 := S.base0)
    (dst0 := S.dst0)
    (base1 := S.base1)
    (dst1 := S.dst1)
    (base2 := S.base2)
    (dst2 := S.dst2)
    (p0 := S.p0)
    (p1 := S.p1)
    (p2 := S.p2)
    (U0 := S.U0)
    (U1 := S.U1)
    (U2 := S.U2)
    (J := S.J)
    (src := S.src)
    (NL := S.NL)
    (M := S.M)
    (free := S.free)
    (a := S.a)
    (bank := S.bank)
    (powers := S.powers)
    (W := S.W)
    (L := S.L)
    (keyBase := S.keyBase)
    (valueBase := S.valueBase)
    (weightBase := S.weightBase)
    (weightU := S.weightU)
    (factor := S.factor)
    (groups := S.groups)
    (U := S.U)
    (d := d) μ S.input weight S.codes S.key S.group
    H.hw H.hm H.hbase0 H.hnext0 H.hbase1 H.hnext1 H.hbase2 H.hinitEnd H.hsrc H.hweights H.hbank H.hpowerEnd H.hkeyBase H.hkeyEnd H.hvalues H.hb0 H.hb1 H.hb2 H.hw0 H.hw1 H.hw2 H.hM H.hjoinWord H.hlookupWord H.hgroupWord H.hgroupSpace H.hfactor H.hweighted H.hhistWord H.hinput H.hinputBound H.hweightRead H.hweightBound H.hglobal H.hcodes H.hcodeBound H.hpowers H.hsorted H.hwordCode H.hkey H.hgroupCode H.hgroup H.hL H.hn H.hd
  exact LightTernarySourceCountHost.source_receipt S.argv μ S.input
    (dictionary S.xs S.p0 S.J) enumeration S.key S.group weight
    H.hkey H.hinjective H.hfactorModel hs

/-- A source's immutable read arrays remain ready after earlier kernels have
modified only workspace beyond the caller's preserved boundary. -/
theorem Ready.transport {N : ℕ} {S : Setup} {lim : Limits} {d keep : ℕ}
    {μ ν : ℕ→ℤ} {weight : ℕ→ℤ} {enumeration : ℕ→TernaryJointType.TritWord N}
    (H : Ready S lim d μ weight enumeration) (hkeep : Kept μ ν keep)
    (hsrc : S.src+S.NL≤keep) (hweights : S.weightBase+S.NL≤keep)
    (hcodes : S.a+S.bank≤keep) (hpowers : S.powers+(S.W+1)≤keep) :
    Ready S lim d ν weight enumeration := by
  refine {H with hinput := ?_,hweightRead := ?_,hcodes := ?_,hpowers := ?_}
  · intro i hi
    exact (hkeep _ (by omega)).trans (H.hinput i hi)
  · intro i hi
    exact (hkeep _ (by omega)).trans (H.hweightRead i hi)
  · intro i hi
    exact (hkeep _ (by omega)).trans (H.hcodes i hi)
  · intro i hi
    exact (hkeep _ (by omega)).trans (H.hpowers i hi)

end ThreeSum.TernarySourceExecutionFactory
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


