-- Prove2me | Definitions.hex_04.hex_fa.Def_WSubmissionWeightedGlobalTernaryArenaSourceSetup
-- name    : WSubmissionWeightedGlobalTernaryArenaSourceSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:50:28.999787+00:00
-- url     : https://prove2.me/theorems/04fa61dc-4ad7-5e11-8f94-9e90c7465836
-- title:
--   W module Submission.Weighted.Global.TernaryArenaSourceSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_95.hex_ed.Def_WSubmissionWeightedGlobalTernaryNativeCompleteFrontend
import Definitions.hex_54.hex_35.Def_WSubmissionWeightedGlobalTernaryArenaFrontendResources
import Definitions.hex_de.hex_ed.Def_WSubmissionThreeSumTernaryAddressDecode
import Definitions.hex_ca.hex_55.Def_WSubmissionWeightedBankCanonical
import Definitions.hex_13.hex_6b.Def_WSubmissionWeightedGlobalLightTernaryPrefixSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaSourceSetup
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaLayout
open TernaryCanonicalDictionaries LightTernarySourceHost WeightedGlobalNativeCompleteFrontend
set_option maxHeartbeats 3000000
variable {p m F r : ℕ} [Fact p.Prime]

structure Input where
  free : ℕ
  capacity : ℕ
  prefixFree : ℕ
  nB : ℕ
  nC : ℕ
  leftInput : ℕ→ℤ
  rightInput : ℕ→ℤ
  targets : ℕ→ℤ
  positions : ℕ→ℕ
  requesterCount : ℕ
  weightCap : ℕ
  queryTime : ℕ

def N (m r : ℕ) : ℕ := r*fixedLength m
def cut (m r : ℕ) : ℕ := LightWeightedGlobalPrefixSetup.T m r
def bankCodes (m r : ℕ) := WeightedAddresses.codes (N m r) (cut m r)
def nb (m r : ℕ) := (bankCodes m r).length
def alphaRank (m : ℕ) : ℕ := fixedAlpha m 1+2*fixedAlpha m 2

def source (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) (right : Bool) :
    TernarySourceExecutionFactory.Setup :=
  let slot := if right then 39 else 30
  let recs := localRecords maps cap right
  let words := recs.map wordCode
  let groups := recs.map mapCode
  { xs := recs.map (native right maps)
    ys := words
    zs := groups
    base0 := addr I.free I.capacity slot
    dst0 := addr I.free I.capacity (slot+1)
    base1 := addr I.free I.capacity (slot+2)
    dst1 := addr I.free I.capacity (slot+3)
    base2 := addr I.free I.capacity (slot+4)
    dst2 := addr I.free I.capacity (slot+5)
    p0 := p
    p1 := 4^(fixedLength m)
    p2 := F
    U0 := p
    U1 := 4^(fixedLength m)
    U2 := F
    J := r
    src := addr I.free I.capacity (if right then 17 else 16)
    NL := if right then I.nC else I.nB
    M := p^r
    free := addr I.free I.capacity (slot+6)
    a := I.prefixFree
    bank := nb m r
    powers := I.prefixFree+4^(N m r)
    W := 2*N m r
    L := 2*N m r
    keyBase := addr I.free I.capacity (slot+7)
    valueBase := addr I.free I.capacity (slot+8)
    weightBase := addr I.free I.capacity (if right then 29 else 28)
    weightU := I.weightCap
    factor := 2^(r*fixedAlpha m 2)
    groups := F^r
    U := p*(p+1)^r
    input := if right then I.rightInput else I.leftInput
    codes := fun i => (bankCodes m r).getD i 0
    key := fun i => (bankCodes m r).idxOf (dictionary words (4^(fixedLength m)) r i).toNat
    group := fun i => (dictionary groups F r i).toNat }

def entries (maps : Fin F→Weight m p) (τ : ℕ) (I : Input) :=
  TernaryWantedBatchIndex.entries p (4^(fixedLength m)) F r
    (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
    (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) I.targets I.positions I.requesterCount

def nearConfig (I : Input) (right : Bool) (V : ℕ) : LightWeightedNearPair.Config :=
  WeightedGlobalArenaFrontendResources.config I.free I.capacity (N m r) V I.prefixFree (nb m r)
    (addr I.free I.capacity (if right then 51 else 50)+N m r*nb m r)
    (cut m r) (r*alphaRank m) (if right then 62 else 58)

def valueCap (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) : ℕ :=
  2^(r*fixedAlpha m 2)*I.weightCap*
    (I.nB*(localRecords maps cap false).length^r+I.nC*(localRecords maps cap true).length^r+1)

def front (maps : Fin F→Weight m p) (τ cap : ℕ) (localQ : WeightedGlobalGoodOutputCatalog.Output m)
    (I : Input) : WeightedCountExecutionFactory.Setup (N m r) :=
  { f := nearConfig (m := m) (r := r) I false (valueCap (r := r) maps cap I)
    g := nearConfig (m := m) (r := r) I true (valueCap (r := r) maps cap I)
    Qstar := WeightedGlobalRepeatedWords.canonical (fun _ : Fin r => localQ.val)
    Q := fun i => TernaryAddressDecode.word (N m r) (TernaryWantedBatchIndex.get (entries (r := r) maps τ I) i).2.1
    group := fun i => (TernaryWantedBatchIndex.get (entries (r := r) maps τ I) i).2.2
    E := WeightedBankCanonical.enumeration (N m r) (cut m r)
    bankPowers := addr I.free I.capacity 49
    keyBase := addr I.free I.capacity 48
    groups := F^r
    fsource := addr I.free I.capacity 38
    gsource := addr I.free I.capacity 47
    fbase := addr I.free I.capacity 50
    gbase := addr I.free I.capacity 51
    hbase := addr I.free I.capacity 52
    out := addr I.free I.capacity 66
    caps := addr I.free I.capacity 55
    records := addr I.free I.capacity 19
    count := (entries (r := r) maps τ I).length
    dst := addr I.free I.capacity 53
    V := valueCap (r := r) maps cap I
    t := I.queryTime }

def setup (maps : Fin F→Weight m p) (τ cap : ℕ) (localQ : WeightedGlobalGoodOutputCatalog.Output m)
    (I : Input) : WeightedSourceCountExecutionFactory.Setup (N m r) :=
  { left := source (r := r) maps cap I false
    right := source (r := r) maps cap I true
    front := front (r := r) maps τ cap localQ I }

@[simp] theorem setup_left_input (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) :
    (setup (r := r) maps τ cap Q I).left.input=I.leftInput := rfl
@[simp] theorem setup_right_input (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) :
    (setup (r := r) maps τ cap Q I).right.input=I.rightInput := rfl

end ThreeSum.WeightedGlobalArenaSourceSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


