-- Prove2me | Definitions.hex_fc.hex_bb.Def_WSubmissionWeightedGlobalTernaryArenaPrefixInputs
-- name    : WSubmissionWeightedGlobalTernaryArenaPrefixInputs
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:36:01.053476+00:00
-- url     : https://prove2.me/theorems/fcbbb1bf-4903-5b6d-b0c5-eac5b1c4c837
-- title:
--   W module Submission.Weighted.Global.TernaryArenaPrefixInputs
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_12.hex_71.Def_WSubmissionWeightedGlobalTernaryArenaOriginalInputs
import Definitions.hex_7b.hex_5a.Def_WSubmissionWeightedGlobalTernaryArenaPrefixState
import Definitions.hex_2d.hex_6e.Def_WSubmissionWeightedGlobalTernaryArenaPreparedMemory
import Definitions.hex_6e.hex_2d.Def_WSubmissionWeightedGlobalTernaryArenaSeedDataReads
import Definitions.hex_32.hex_b6.Def_WSubmissionWeightedGlobalTernaryArenaTensorGuardAllocation
import Definitions.hex_03.hex_7d.Def_WSubmissionWeightedGlobalTernaryArenaCandidateGuardAllocation
import Definitions.hex_63.hex_f2.Def_WSubmissionWeightedGlobalTernaryArenaCandidateScoreBounds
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
namespace ThreeSum.WeightedGlobalArenaPrefixInputs
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaLayout
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSeedData
open WeightedGlobalArenaSelectedBudgets WeightedGlobalArenaAllocation
open TernaryOriginalRowMenu WeightedGlobalNativeCompleteFrontend
open TernaryExtensionEncoding
open LightWeightedGlobalSeedScoreFactory
variable {p m F : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000


theorem cell_lt {base count width i k stop : ℕ}
    (hend : base+count*width≤stop) (hi : i<count) (hk : k<width) :
    base+i*width+k<stop := by nlinarith

/-- The retained prefix state supplies all old-key and span reads. Every
other read is transported from the actual immutable initialization. -/
theorem reads (I : Input) (A : Inputs) (j featureBound tagBound positionCap seedCount ordinal : ℕ)
    (ℓ : E→ₗ[ZMod p] ZMod p) (seeds : ℕ→E×E)
    (L R O : ℕ→ℕ→ℤ) (s : State (p := p) A) (catalog : ℕ→ℕ→ℕ) (initial μ : ℕ→ℤ)
    (h : Originals I A seedCount featureBound tagBound positionCap ℓ seeds L R O initial)
    (H : WeightedGlobalArenaPrefixState.Memory I A (fun i t => L i t.val) (fun i t => R i t.val)
      (fun i t => O i t.val) j s catalog initial μ)
    (hi : ordinal<seedCount) :
    WeightedGlobalArenaSeedPrimitiveGuards.Reads I A ordinal
      (data I A j featureBound ordinal ℓ (seeds ordinal) s.row
        (fun i t => L i t.val) (fun i t => R i t.val) (fun i t => O i t.val) s.rows catalog) μ positionCap := by
  apply WeightedGlobalArenaSeedDataReads.reads I A j featureBound ordinal positionCap ℓ (seeds ordinal)
    s.row _ _ _ s.rows catalog μ h.BEnd h.CEnd h.OEnd ?_ h.positionEnd h.feature
    (fun i hi t => h.BBound i hi t.val t.isLt)
    (fun i hi t => h.CBound i hi t.val t.isLt)
    (fun i hi t => h.OBound i hi t.val t.isLt)
    ?_ ?_ ?_ ?_ H.B H.Cvalues H.Ovalues H.represents H.bounded H.read ?_ h.positionBound
  · have hh:=Nat.mul_le_mul_right (A.J+2) (show ordinal+1≤seedCount by omega)
    nlinarith [h.menuEnd]
  · intro i hi k hk
    exact (H.immutable _ (cell_lt h.BEnd hi hk)).trans (h.BRead i hi k hk)
  · intro i hi k hk
    exact (H.immutable _ (cell_lt h.CEnd hi hk)).trans (h.CRead i hi k hk)
  · intro i hi k hk
    exact (H.immutable _ (cell_lt h.OEnd hi hk)).trans (h.ORead i hi k hk)
  · intro k hk
    exact (H.immutable _ (cell_lt h.menuEnd hi hk)).trans (h.menuRead ordinal hi k hk)
  · intro i hi
    have hp:=h.positionEnd
    exact (H.immutable _ (by omega)).trans (h.positionRead i hi)

/-- Full concrete controller readiness from the real retained prefix memory,
the physically emitted host header and the enumerated bank. No kernel
execution, source model, per-candidate guard or score oracle is assumed. -/
theorem ready {lim : Limits} {depth K H M b drift scale n U seedCount featureBound tagBound positionCap j : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (Alloc : Allocation maps τ cap M b K H drift scale)
    (I : Input) (A : Inputs) (ℓ : E→ₗ[ZMod p] ZMod p) (seeds : ℕ→E×E)
    (L R O : ℕ→ℕ→ℤ) (s : State (p := p) A) (catalog : ℕ→ℕ→ℕ) (initial μ : ℕ→ℤ)
    (hok : (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim I.free depth)
    (hcap : I.capacity=capacity Alloc.D Alloc.E (n+U))
    (hr : j+1≤Nat.clog M (n^2)) (hJ : A.J=LightWeightedGlobalDimensions.J M b n U)
    (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hpos : positionCap≤n)
    (hseeds : seedCount≤(p^(LightWeightedGlobalDimensions.dim M b p K n U))^2)
    (hweight : I.weightCap≤WeightedGlobalArenaPrefixFootprints.weight H (4^fixedLength m) U)
    (htag : tagBound≤2*(4^fixedLength m)+1) (hweightLower : tagBound^2≤I.weightCap)
    (hprefix : I.prefixFree=addr I.free I.capacity 13)
    (hfamily : 1<F) (hN : 0<N m (j+1))
    (hlocal : ∀right,0<(localRecords maps cap right).length)
    (htime : WeightedGlobalArenaCountReady.queryTime (m := m) (r := j+1) I (valueCap (r := j+1) maps cap I)≤I.queryTime)
    (hcodes : Seg μ I.prefixFree ((bankCodes m (j+1)).map (fun c => (c : ℤ))))
    (hpowers : LightSubsetAddress.Powers μ (I.prefixFree+4^(N m (j+1))) (2*N m (j+1)))
    (ret : ℤ) (hheader : Seg μ (addr I.free I.capacity 1)
      (WeightedGlobalArenaHeaderAgreement.emittedHeader I p m F j Q ret))
    (h : Originals I A seedCount featureBound tagBound positionCap ℓ seeds L R O initial)
    (HM : WeightedGlobalArenaPrefixState.Memory I A (fun i t => L i t.val) (fun i t => R i t.val)
      (fun i t => O i t.val) j s catalog initial μ)
    (hτ : 0<τ) (hnonempty : 1≤(WeightedGlobalGoodOutputCatalog.raws maps τ).length) :
    WeightedGlobalArenaControllerCore.InputsReady (lim := lim) (depth := depth) (K := K)
      (U := tagBound) (n := seedCount) (positionCap := positionCap) maps τ cap Q I A
      (fun ordinal => data I A j featureBound ordinal ℓ (seeds ordinal) s.row
        (fun i t => L i t.val) (fun i t => R i t.val) (fun i t => O i t.val) s.rows catalog) μ L R := by
  let D := fun ordinal => data I A j featureBound ordinal ℓ (seeds ordinal) s.row
    (fun i t => L i t.val) (fun i t => R i t.val) (fun i t => O i t.val) s.rows catalog
  have leftRead (i : ℕ) (hi : i<I.nB) (t : ℕ) (ht : t<A.J+2) :
      μ (A.leftTagged+i*(A.J+2)+TernarySignedLayout.offset A.J t)=L i t :=
    (HM.immutable _ (cell_lt h.leftEnd hi (TernarySignedLayout.offset_lt ht))).trans (h.leftRead i hi t ht)
  have rightRead (i : ℕ) (hi : i<I.nC) (t : ℕ) (ht : t<A.J+2) :
      μ (A.rightTagged+i*(A.J+2)+TernarySignedLayout.offset A.J t)=R i t :=
    (HM.immutable _ (cell_lt h.rightEnd hi (TernarySignedLayout.offset_lt ht))).trans (h.rightRead i hi t ht)
  obtain ⟨hend,hword,hdepth,hspace⟩:=WeightedGlobalArenaAllocationResources.ok Alloc hok
  rw [←hcap] at hend hword hdepth
  have HC : WeightedGlobalArenaPrefixFootprints.Fits I.capacity
      (WeightedGlobalArenaPrefixFootprints.numbers maps τ cap M b K H drift scale n U (j+1)) := by
    rw [hcap]
    exact Alloc.fits n U (j+1) hr
  have hjC : j+1≤I.capacity := by
    have hh:=HC.depth
    dsimp only [WeightedGlobalArenaPrefixFootprints.numbers] at hh
    omega
  refine ⟨hprefix,hτ,hnonempty,?_,?_,?_,?_⟩
  · intro ordinal hi
    exact reads I A j featureBound tagBound positionCap seedCount ordinal ℓ seeds L R O s catalog initial μ h HM hi
  · intro ordinal hi
    exact WeightedGlobalArenaTensorGuardAllocation.tensor_hardware maps τ cap Q Alloc I A (D ordinal) μ L R
      hend hword (by omega) hspace hcap hr hJ hnB hnC hO hweight htag hweightLower hprefix hfamily hN hlocal htime hcodes hpowers ret
      (by simpa only [Nat.add_sub_cancel] using hheader)
      (h.leftEnd.trans (by unfold addr;omega)) (h.rightEnd.trans (by unfold addr;omega))
      leftRead rightRead h.leftBound h.rightBound
  · intro ordinal hi
    have rr:=WeightedGlobalArenaCandidateGuardAllocation.resources maps τ cap Alloc I A (D ordinal)
      hok hcap hr hJ hnB hnC hO hpos h.feature h.feature h.feature (hi.trans_le hseeds)
    exact { rr with depth := by omega }
  · intro ordinal hi
    have hh:=WeightedGlobalArenaCandidateScoreBounds.allocated maps τ cap M b K H drift scale tagBound
      Alloc Q I A ordinal n U (D ordinal) L R hok hcap hr hJ hnB hnC hO htag h.leftBound h.rightBound
    exact hh.2.2.1.trans hh.2.2.2

/-- The genuine preparation execution discharges every bank/header/read premise
of controller readiness, including preservation of the old selected span. -/
theorem prepared_ready {lim : Limits} {depth K H M b drift scale n U seedCount featureBound tagBound positionCap j : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (Alloc : Allocation maps τ cap M b K H drift scale)
    (I : Input) (A : Inputs) (ℓ : E→ₗ[ZMod p] ZMod p) (seeds : ℕ→E×E)
    (L R O : ℕ→ℕ→ℤ) (s : State (p := p) A) (catalog : ℕ→ℕ→ℕ) (initial μ ν : ℕ→ℤ)
    (hok : (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim I.free depth)
    (hcap : I.capacity=capacity Alloc.D Alloc.E (n+U))
    (hr : j+1≤Nat.clog M (n^2)) (hJ : A.J=LightWeightedGlobalDimensions.J M b n U)
    (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hpos : positionCap≤n)
    (hseeds : seedCount≤(p^(LightWeightedGlobalDimensions.dim M b p K n U))^2)
    (hweight : I.weightCap≤WeightedGlobalArenaPrefixFootprints.weight H (4^fixedLength m) U)
    (htag : tagBound≤2*(4^fixedLength m)+1) (hweightLower : tagBound^2≤I.weightCap)
    (hprefix : I.prefixFree=addr I.free I.capacity 13)
    (hfamily : 1<F) (hN : 0<N m (j+1))
    (hlocal : ∀right,0<(localRecords maps cap right).length)
    (htime : WeightedGlobalArenaCountReady.queryTime (m := m) (r := j+1) I (valueCap (r := j+1) maps cap I)≤I.queryTime)
    (h : Originals I A seedCount featureBound tagBound positionCap ℓ seeds L R O initial)
    (HM : WeightedGlobalArenaPrefixState.Memory I A (fun i t => L i t.val) (fun i t => R i t.val)
      (fun i t => O i t.val) j s catalog initial μ)
    (U0 alpha beta budgetScale : ℕ)
    (HP : LightWeightedGlobalPrefixStep.Prepared
      (WeightedGlobalArenaPrefixPrepare.inputs p m F j A.J n U0 alpha beta budgetScale I Q) μ ν)
    (hTemplate : Seg μ (addr I.free I.capacity 0) (WeightedGlobalArenaHeaderAgreement.templateValues I p m F))
    (hτ : 0<τ) (hnonempty : 1≤(WeightedGlobalGoodOutputCatalog.raws maps τ).length) :
    WeightedGlobalArenaControllerCore.InputsReady (lim := lim) (depth := depth) (K := K)
      (U := tagBound) (n := seedCount) (positionCap := positionCap) maps τ cap Q I A
      (fun ordinal => data I A j featureBound ordinal ℓ (seeds ordinal) s.row
        (fun i t => L i t.val) (fun i t => R i t.val) (fun i t => O i t.val) s.rows catalog) ν L R := by
  have HC : WeightedGlobalArenaPrefixFootprints.Fits I.capacity
      (WeightedGlobalArenaPrefixFootprints.numbers maps τ cap M b K H drift scale n U (j+1)) := by
    rw [hcap]
    exact Alloc.fits n U (j+1) hr
  obtain ⟨hB,hC,hOut,_,hspan,_,_,_⟩:=WeightedGlobalArenaPrimitiveBounds.spatial (r := j+1)
    maps τ cap M b K H drift scale I A n U hJ hnB hnC hO HC
  have h106 : 106≤I.capacity := by
    have hh:=capacity_pos Alloc.D Alloc.E (n+U)
    rw [←hcap] at hh
    omega
  have hSpan : A.J*p^j≤I.capacity := by simpa only [Nat.add_sub_cancel] using hspan
  obtain ⟨HM',codes,powers,ret,header⟩:=WeightedGlobalArenaPreparedMemory.prepared I A j n U0 alpha beta
    budgetScale Q (fun i t => L i t.val) (fun i t => R i t.val) (fun i t => O i t.val)
    s catalog initial μ ν HP hprefix h106 hB hC hOut hSpan hTemplate HM
  exact ready maps τ cap Q Alloc I A ℓ seeds L R O s catalog initial ν hok hcap hr hJ
    hnB hnC hO hpos hseeds hweight htag hweightLower hprefix hfamily hN hlocal htime
    (by
      change Seg ν I.prefixFree (List.map id
        ((bankCodes m (j+1)).flatMap (fun (a : ℕ) => [(a : ℤ)])))
      simpa only [←List.map_eq_flatMap,List.map_id] using codes)
    powers ret header h HM' hτ hnonempty

end ThreeSum.WeightedGlobalArenaPrefixInputs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


