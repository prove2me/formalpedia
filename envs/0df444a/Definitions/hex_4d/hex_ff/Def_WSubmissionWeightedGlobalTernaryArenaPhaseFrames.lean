-- Prove2me | Definitions.hex_4d.hex_ff.Def_WSubmissionWeightedGlobalTernaryArenaPhaseFrames
-- name    : WSubmissionWeightedGlobalTernaryArenaPhaseFrames
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:40:45.638435+00:00
-- url     : https://prove2.me/theorems/4dffad6b-bdb0-500b-926e-fe026c895449
-- title:
--   W module Submission.Weighted.Global.TernaryArenaPhaseFrames
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_f2.hex_14.Def_WSubmissionWeightedGlobalTernaryArenaPhase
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
namespace ThreeSum.WeightedGlobalArenaPhaseFrames
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory
open WeightedGlobalArenaControllerPlan WeightedGlobalArenaScoreScan
variable {p m F : ℕ} [Fact p.Prime]
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

/-- These are exactly the low immutable arena bands: the host template and
seed template/constants, before the live seed record at slot three. -/
def Stable (I : Input) (x : ℕ) : Prop :=
  x<addr I.free I.capacity 1 ∨
    (addr I.free I.capacity 2≤x ∧ x<addr I.free I.capacity 3)

/-- Real preparation, replay/span extension and commit receipts preserve
both immutable arena bands. This contains no execution or frame callback. -/
theorem receipts {I : Input} {A : Inputs} {j J n U0 a b scale K R S i : ℕ}
    {D : Family (config p (j+1) I A 0)} {μ ν ξ ω : ℕ→ℤ}
    {raws : List ℤ} {words maps : List ℕ}
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (hcap : 106≤I.capacity)
    (HP : LightWeightedGlobalPrefixStep.Prepared
      (WeightedGlobalArenaPrefixPrepare.inputs p m F j J n U0 a b scale I
        Q) μ ν)
    (HF : Final I D K R S i (addr I.free I.capacity 8) raws words maps ν ξ)
    (HC : LightWeightedGlobalPrefixFinish.Committed (config p (j+1) I A 0) (p^j*p)
      (addr I.free I.capacity 8) ξ ω) :
    ∀x,Stable I x→ω x=μ x := by
  intro x hx
  have hx3 : x<addr I.free I.capacity 3 := by
    simp only [Stable,addr] at hx ⊢
    omega
  have hx4 : x<addr I.free I.capacity 4 := by unfold addr at *;omega
  have hx8 : x<addr I.free I.capacity 8 := by unfold addr at *;omega
  have hx13 : x<addr I.free I.capacity 13 := by unfold addr at *;omega
  have hxhost : x<addr I.free I.capacity 1 ∨ addr I.free I.capacity 1+106≤x := by
    simp only [Stable,addr] at hx ⊢
    omega
  have hprotect : Protected I x := by
    unfold Protected Stable addr at *
    omega
  obtain ⟨ρ,hReplay,hSpan⟩:=HF
  calc
    ω x=ξ x := HC.1 x hx4
    _=ρ x := hSpan.2.2.2 x (Or.inl hx8)
    _=ν x := hReplay.1 x hprotect
    _=μ x := WeightedGlobalPrefixSeedHeader.prepared_kept_regions HP x hx13 hxhost (Or.inl hx3)


open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSeedData WeightedGlobalArenaPrefixInputs WeightedGlobalNativeCompleteFrontend
open WeightedGlobalArenaSelectedBudgets WeightedGlobalArenaAllocation WeightedGlobalArenaPhase
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]

/-- Full concrete phase output preserves the templates and stored constants;
all frames are derived from the actual phase's component receipts. -/
theorem output {lim : Limits} {depth K H M b drift scale n U seedCount featureBound tagBound positionCap j U0 alpha beta budgetScale : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (Alloc : Allocation maps τ cap M b K H drift scale)
    (I : Input) (A : Inputs) (ℓ : E→ₗ[ZMod p] ZMod p) (seeds : ℕ→E×E)
    (L R O : ℕ→ℕ→ℤ) (s : State (p := p) A) (catalog : ℕ→ℕ→ℕ) (initial μ : ℕ→ℤ)
    (hok : (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim I.free (depth+1))
    (hcap : I.capacity=capacity Alloc.D Alloc.E (n+U))
    (hm : 0<m) (hr : j+1≤Nat.clog M (n^2)) (hJ : A.J=LightWeightedGlobalDimensions.J M b n U)
    (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hpos : positionCap≤n) (hseeds : seedCount≤(p^(LightWeightedGlobalDimensions.dim M b p K n U))^2)
    (hweight : I.weightCap≤WeightedGlobalArenaPrefixFootprints.weight H (4^fixedLength m) U)
    (htag : tagBound≤2*(4^fixedLength m)+1) (hweightLower : tagBound^2≤I.weightCap)
    (hprefix : I.prefixFree=addr I.free I.capacity 13) (hfamily : 1<F)
    (hlocal : ∀right,0<(localRecords maps cap right).length)
    (htime : WeightedGlobalArenaCountReady.queryTime (m:=m) (r:=j+1) I (valueCap (r:=j+1) maps cap I)≤I.queryTime)
    (h : Originals I A seedCount featureBound tagBound positionCap ℓ seeds L R O initial)
    (HM : WeightedGlobalArenaPrefixState.Memory I A (fun i t=>L i t.val) (fun i t=>R i t.val)
      (fun i t=>O i t.val) j s catalog initial μ)
    (hTemplate : Seg μ (addr I.free I.capacity 0) (WeightedGlobalArenaHeaderAgreement.templateValues I p m F))
    (hSeed : Seg μ (addr I.free I.capacity 3)
      (LightWeightedGlobalPrefixFinish.header (config p j I A 0) seedCount (p^j) (p^j) (alpha^j)
        (9^j*n^2) (9^j*n^2) (U0*(beta*budgetScale)^j) (addr I.free I.capacity 8)))
    (hPrepare : WeightedGlobalArenaPrefixPrepare.envelope
      (WeightedGlobalArenaPrefixPrepare.inputs p m F j A.J n U0 alpha beta budgetScale I Q)≤I.capacity)
    (hτ : 0<τ) (hnonempty : 1≤(WeightedGlobalGoodOutputCatalog.raws maps τ).length)
    (hSelector : (LightTernaryRowSelector.word seedCount
      (WeightedGlobalArenaPrefixFootprints.numbers maps τ cap M b K H drift scale n U (j+1)).candidateScore
      (p^(j+1)) (p^(j+1)) (alpha^(j+1)) (9^(j+1)*n^2) (9^(j+1)*n^2)
      (U0*(beta*budgetScale)^(j+1)):ℤ)≤lim.word)
    (hGood : ∃i<seedCount,LightTernaryRowSelector.Good
      (family maps τ cap tagBound Q I A j featureBound ℓ seeds L R O s catalog).flag
      (family maps τ cap tagBound Q I A j featureBound ℓ seeds L R O s catalog).scoreB
      (family maps τ cap tagBound Q I A j featureBound ℓ seeds L R O s catalog).scoreC
      ((family maps τ cap tagBound Q I A j featureBound ℓ seeds L R O s catalog).scoreP K)
      (p^(j+1)) (p^(j+1)) (alpha^(j+1)) (9^(j+1)*n^2) (9^(j+1)*n^2) (U0*(beta*budgetScale)^(j+1)) i)
    (ω : ℕ→ℤ) (hω : (WeightedGlobalArenaPhase.phase (depth:=depth) (K:=K) (H:=H) (M:=M) (b:=b) (drift:=drift)
      (scale:=scale) (n:=n) (U:=U) (seedCount:=seedCount) (featureBound:=featureBound)
      (tagBound:=tagBound) (positionCap:=positionCap) (j:=j) (U0:=U0) (alpha:=alpha)
      (beta:=beta) (budgetScale:=budgetScale) maps τ cap Q Alloc I A ℓ seeds L R O s catalog
      initial μ hok hcap hm hr hJ hnB hnC hO hpos hseeds hweight htag hweightLower hprefix
      hfamily hlocal htime h HM hTemplate hSeed hPrepare hτ hnonempty hSelector hGood).Output ω) :
    ∀x,Stable I x→ω x=μ x := by
  obtain ⟨ν,HP,ξ,HF,HC,_⟩:=hω
  simp only [WeightedGlobalArenaPhase.phase] at HF HC HP
  dsimp only [WeightedGlobalArenaControllerPlan.plan] at HF
  change WeightedGlobalArenaControllerPlan.Final (p:=p) (r:=j+1) I _ K (4^fixedLength m) F _
    (addr I.free I.capacity 8) (WeightedGlobalGoodOutputCatalog.raws maps τ)
    (WeightedGlobalGoodOutputCatalog.wordCodes maps τ) (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) ν ξ at HF
  change LightWeightedGlobalPrefixFinish.Committed (config p (j+1) I A 0) (p^j*p)
    (addr I.free I.capacity 8) ξ ω at HC
  have h106 : 106≤I.capacity := by
    have hh:=capacity_pos Alloc.D Alloc.E (n+U)
    rw [←hcap] at hh
    omega
  exact receipts Q h106 HP HF HC

/-- The preserved low bands retain the exact host template segment. -/
theorem template {I : Input} {μ ω : ℕ→ℤ} {xs : List ℤ}
    (hframe : ∀x,Stable I x→ω x=μ x) (hlen : xs.length≤I.capacity)
    (hseg : Seg μ (addr I.free I.capacity 0) xs) :
    Seg ω (addr I.free I.capacity 0) xs := by
  intro i hi
  have hx : addr I.free I.capacity 0+i<addr I.free I.capacity 1 := by
    unfold addr
    omega
  rw [hframe _ (Or.inl hx)]
  exact hseg i hi

/-- The seed template and its adjoining three-word constant block survive
all actual phase writes. -/
theorem seed_region {I : Input} {μ ω : ℕ→ℤ} {xs : List ℤ} {offset : ℕ}
    (hframe : ∀x,Stable I x→ω x=μ x) (hlen : offset+xs.length≤I.capacity)
    (hseg : Seg μ (addr I.free I.capacity 2+offset) xs) :
    Seg ω (addr I.free I.capacity 2+offset) xs := by
  intro i hi
  have hx : addr I.free I.capacity 2≤addr I.free I.capacity 2+offset+i ∧
      addr I.free I.capacity 2+offset+i<addr I.free I.capacity 3 := by
    unfold addr
    omega
  rw [hframe _ (Or.inr hx)]
  exact hseg i hi

/-- The original input-length sentinel fits the canonical 2N-bit mask.
This uses the true input length, even when deduplication shrinks the arrays. -/
theorem input_lt_mask {n M r L : ℕ} (hn : 1<n) (hsize : n^2≤M^r) (hM : M≤4^L) :
    n<2^(2*(r*L)) := by
  calc
    n<n^2 := by nlinarith
    _≤M^r := hsize
    _≤(4^L)^r := Nat.pow_le_pow_left hM r
    _=2^(2*(r*L)) := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul]
      congr 1
      ring

end ThreeSum.WeightedGlobalArenaPhaseFrames
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


