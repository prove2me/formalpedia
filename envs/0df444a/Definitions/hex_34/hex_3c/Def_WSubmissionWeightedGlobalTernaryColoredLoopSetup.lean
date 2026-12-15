-- Prove2me | Definitions.hex_34.hex_3c.Def_WSubmissionWeightedGlobalTernaryColoredLoopSetup
-- name    : WSubmissionWeightedGlobalTernaryColoredLoopSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:47:00.223311+00:00
-- url     : https://prove2.me/theorems/343cbdd2-510a-5488-9143-a6d867c59595
-- title:
--   W module Submission.Weighted.Global.TernaryColoredLoopSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_9e.hex_f1.Def_WSubmissionWeightedGlobalTernaryConcreteProfile
import Definitions.hex_5d.hex_50.Def_WSubmissionWeightedGlobalTernaryArenaLoopState
import Definitions.hex_a9.hex_fc.Def_WSubmissionWeightedGlobalTernaryPreparedOriginals
import Definitions.hex_67.hex_4b.Def_WSubmissionWeightedGlobalTernaryArenaPrefixPrepareAllocation
import Definitions.hex_e6.hex_c5.Def_WSubmissionWeightedGlobalTernaryArenaSelectorAllocation
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredLoopSetup
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open WeightedGlobalConcreteProfile WeightedGlobalLocalParameters
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
variable {κ : ℕ}

def J (P : Profile κ) (n : ℕ) :=LightWeightedGlobalDimensions.J P.M P.radix n (n^κ)
def rounds (P : Profile κ) (n : ℕ) :=LightWeightedGlobalDimensions.r P.M n
def dim (P : Profile κ) (n : ℕ) :=LightWeightedGlobalDimensions.dim P.M P.radix P.p P.K n (n^κ)
def q (P : Profile κ) (n : ℕ) :=P.p^(dim P n)
def cells (P : Profile κ) (n : ℕ) :=capacity P.allocation.D P.allocation.E (n+n^κ)
def weight (P : Profile κ) (n : ℕ) :=WeightedGlobalArenaPrefixFootprints.weight P.H (4^fixedLength P.m) (n^κ)

def baseInput (P : Profile κ) (n free : ℕ) (A B C : List ℤ) : Input :=
  WeightedGlobalPreparedOriginals.input free n (n^κ) (J P n) (cells P n) (weight P n) 0 A B C

/-- A finite proof-only time maximum. No list of queries or answers is
provided to the executable. -/
def queryTime (P : Profile κ) (n free : ℕ) (A B C : List ℤ) : ℕ :=
  (Finset.range (rounds P n+1)).sup fun j =>
    WeightedGlobalArenaCountReady.queryTime (m:=P.m) (r:=j) (baseInput P n free A B C)
      (valueCap (r:=j) P.maps P.cap (baseInput P n free A B C))

def input (P : Profile κ) (n free : ℕ) (A B C : List ℤ) : Input :=
  {baseInput P n free A B C with queryTime:=queryTime P n free A B C}

def arrays (P : Profile κ) (n free menu : ℕ) (A B C : List ℤ) : Inputs :=
  WeightedGlobalPreparedOriginals.inputs free n (J P n) menu A B C

def initialBudget (P : Profile κ) (n : ℕ) (A : List ℤ) :=
  LightTernaryInitialBudgets.initial P.K P.radix n (J P n) (A.length*2^(J P n))

abbrev Extension (P : Profile κ) (n c : ℕ) :=
  AdjoinRoot (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c)

theorem dim_pos (P : Profile κ) (n : ℕ) : 0<dim P n :=
  TernaryExtensionEncoding.menuDegree_pos (p:=P.p) (J P n+2) P.K

/-- Every field, dimension, endpoint and immutable row of the loop model is
fixed by actual preprocessing and the particular irreducible found at runtime. -/
def setup (P : Profile κ) (n free menu c : ℕ) (A B C : List ℤ) (μ : ℕ→ℤ)
    [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))] :
    WeightedGlobalArenaLoop.Setup P.p P.m P.F P.K (q P n*q P n) (Extension P n c) where
  maps:=P.maps
  threshold:=P.threshold
  cap:=P.cap
  Q:=P.output
  M:=P.M
  radix:=P.radix
  H:=P.H
  drift:=P.drift
  scale:=P.scale
  allocation:=P.allocation
  input:=input P n free A B C
  arrays:=arrays P n free menu A B C
  n:=n
  U:=n^κ
  rounds:=rounds P n
  U0:=initialBudget P n A
  featureBound:=P.radix
  tagBound:=P.radix
  positionCap:=n
  valueTag:=n^κ
  V:=0
  scoreBound:=0
  enumeration:=WeightedGlobalComputedExtensionMenu.seeds
  ell:=WeightedGlobalComputedExtensionMenu.functional (dim_pos P n)
  L:=WeightedGlobalArenaSelectedSigned.left (n^κ) P.radix (J P n) (fun i=>B.getD i 0)
  R:=WeightedGlobalArenaSelectedSigned.right (n^κ) P.radix (J P n) (fun i=>C.getD i 0)
  O:=WeightedGlobalArenaSelectedSigned.requester (n^κ) P.radix (J P n) (fun i=>A.getD i 0)
  catalogs:=fun _ _ _=>0
  initial:=μ

theorem query_time (P : Profile κ) (n free : ℕ) (A B C : List ℤ) (j : ℕ) (hj : j≤rounds P n) :
    WeightedGlobalArenaCountReady.queryTime (m:=P.m) (r:=j) (input P n free A B C)
      (valueCap (r:=j) P.maps P.cap (input P n free A B C))≤
      (input P n free A B C).queryTime := by
  change WeightedGlobalArenaCountReady.queryTime (m:=P.m) (r:=j) (baseInput P n free A B C)
      (valueCap (r:=j) P.maps P.cap (baseInput P n free A B C))≤queryTime P n free A B C
  exact Finset.le_sup (f:=fun j => WeightedGlobalArenaCountReady.queryTime (m:=P.m) (r:=j)
    (baseInput P n free A B C) (valueCap (r:=j) P.maps P.cap (baseInput P n free A B C)))
    (Finset.mem_range.mpr (by omega))

theorem originals_query_time {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod p) E] {I : Input} {A : Inputs}
    {seedCount featureBound tagBound positionCap : ℕ} {ell : E→ₗ[ZMod p] ZMod p}
    {seeds : ℕ→E×E} {L R O : ℕ→ℕ→ℤ} {μ : ℕ→ℤ}
    (H : WeightedGlobalArenaPrefixInputs.Originals I A seedCount featureBound tagBound positionCap ell seeds L R O μ)
    (t : ℕ) :
    WeightedGlobalArenaPrefixInputs.Originals {I with queryTime:=t} A seedCount featureBound tagBound positionCap ell seeds L R O μ := by
  exact ⟨H.BEnd,H.CEnd,H.OEnd,H.menuEnd,H.positionEnd,H.leftEnd,H.rightEnd,H.feature,
    H.BBound,H.CBound,H.OBound,H.leftBound,H.rightBound,H.BRead,H.CRead,H.ORead,
    H.menuRead,H.positionRead,H.positionBound,H.leftRead,H.rightRead⟩

section Facts
variable (P : Profile κ) (n free menu c : ℕ) (A B C : List ℤ) (μ : ℕ→ℤ)
variable [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]

 theorem field_sizes :
    8*(J P n+2)*P.p^2≤Fintype.card (Extension P n c) ∧
    8*(J P n+2)*P.p^(2*(P.K+P.K))≤Fintype.card (Extension P n c) := by
  apply WeightedGlobalArenaPhaseBudget.field_sizes (J P n) P.K P.K_pos
  exact WeightedGlobalComputedExtensionMenu.field_card

 theorem left_injective (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n^κ) A B C)
    (hinputs : WeightedGlobalArenaFixedParameters.InputGuards P.K P.m P.radix κ n) :
    Function.Injective (fun i : Fin B.length=>fun t : Fin (J P n+2)=>
      (WeightedGlobalArenaSelectedSigned.left (n^κ) P.radix (J P n) (fun j=>B.getD j 0) i.val t.val:ZMod P.p)) := by
  apply WeightedGlobalSignedFeatureHash.left_injective (fun i : Fin B.length=>B.getD i.val 0)
    P.radix_gt_one P.basePrime hinputs.2.2.1
    (fun i=>hmeta.boundB i.val i.isLt) hmeta.injectiveB

 theorem right_injective (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n^κ) A B C)
    (hinputs : WeightedGlobalArenaFixedParameters.InputGuards P.K P.m P.radix κ n) :
    Function.Injective (fun i : Fin C.length=>fun t : Fin (J P n+2)=>
      (WeightedGlobalArenaSelectedSigned.right (n^κ) P.radix (J P n) (fun j=>C.getD j 0) i.val t.val:ZMod P.p)) := by
  apply WeightedGlobalSignedFeatureHash.right_injective (fun i : Fin C.length=>C.getD i.val 0)
    P.radix_gt_one P.basePrime hinputs.2.2.1
    (fun i=>hmeta.boundC i.val i.isLt) hmeta.injectiveC

 theorem budgets (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n^κ) A B C)
    (hinputs : WeightedGlobalArenaFixedParameters.InputGuards P.K P.m P.radix κ n) :
    let S:=setup P n free menu c A B C μ
    ∀j≤S.rounds,WeightedGlobalArenaSelectedBudgets.Budget S.maps S.threshold S.cap S.Q S.input S.arrays
      P.K S.n S.U0 S.L S.R S.O j (S.state j) := by
  have hp9 : 9<P.p := P.primeLarge
  have hp : 3≤P.p := by omega
  have hs:=field_sizes P n c
  have hm : (P.K+P.K).factorial*P.radix^(P.K+P.K)<P.p := by
    simpa only [←two_mul,Profile.radix,Profile.p] using P.minor
  have hh:=WeightedGlobalArenaSignedSelection.budget P.maps P.threshold P.cap (n^κ) 0 0 P.output
    (input P n free A B C) (arrays P n free menu A B C) P.K n P.radix A.length
    (WeightedGlobalComputedExtensionMenu.seeds (p:=P.p) (d:=dim P n) (c:=c))
    (WeightedGlobalComputedExtensionMenu.functional (dim_pos P n))
    (fun i=>A.getD i 0) (fun i=>B.getD i 0) (fun i=>C.getD i 0) (fun _ _ _=>0)
    (rounds P n) hinputs.2.1.le (WeightedGlobalComputedExtensionMenu.functional_ne_zero (dim_pos P n))
    hp P.radix_gt_one P.basePrime hinputs.2.2.1 hmeta.injectiveB hmeta.injectiveC
    hmeta.boundB hmeta.boundC hm hs.1 hs.2 hmeta.lengthB hmeta.lengthC
  exact hh

end Facts

end ThreeSum.WeightedGlobalColoredLoopSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


