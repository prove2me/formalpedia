-- Prove2me | Definitions.hex_8f.hex_04.Def_WSubmissionWeightedGlobalTernaryPrefixPreparedHeader
-- name    : WSubmissionWeightedGlobalTernaryPrefixPreparedHeader
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:28:36.837615+00:00
-- url     : https://prove2.me/theorems/8f04542e-b237-59ce-a02f-470a7e92867a
-- title:
--   W module Submission.Weighted.Global.TernaryPrefixPreparedHeader
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_ee.hex_6a.Def_WSubmissionWeightedGlobalTernaryArenaHeaderAgreement
import Definitions.hex_95.hex_6e.Def_WSubmissionWeightedGlobalLightTernaryPrefixPrepare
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
namespace ThreeSum.WeightedGlobalPrefixPreparedHeader
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaHeaderAgreement
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
variable {p m F : ℕ} [Fact p.Prime]

theorem prefixN_eq (m r : ℕ) : LightWeightedGlobalPrefixSetup.N m r=N m r :=by
  simp only [LightWeightedGlobalPrefixSetup.N,N,WeightedGlobalLocalParameters.fixedLength]
  ring

theorem receipt_segment {μ ν : ℕ→ℤ} (I : Input) (j J : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (hTemplate : Seg μ (addr I.free I.capacity 0) (templateValues I p m F))
    (H : LightWeightedGlobalPrefixPrepare.HeaderReceipt μ ν m F p
      (addr I.free I.capacity 0) (addr I.free I.capacity 1) I.prefixFree
      (WeightedGlobalLocalParameters.fixedAlpha m 2) (alphaRank m)
      (TernaryCodeSemantics.address Q.val) (4^(WeightedGlobalLocalParameters.fixedLength m)) J j
      (p^j) (addr I.free I.capacity 50) (addr I.free I.capacity 51)) :
    ∃ret, Seg ν (addr I.free I.capacity 1) (emittedHeader I p m F j Q ret) :=by
  obtain ⟨μcopy,ret,hCopied,hKept,hν⟩:=H
  refine ⟨ret,?_⟩
  have hs:=LightWeightedGlobalPrefixHeader.result_segment (templateValues_length I) hTemplate hCopied hν
  simpa [LightWeightedGlobalPrefixPrepare.headerLoc,emittedHeader,
    LightWeightedGlobalPrefixHeader.resultHeader,LightWeightedGlobalPrefixHeader.patchList,
    LightWeightedGlobalPrefixHeader.args,LightWeightedGlobalPrefixHeader.locals,LightWeightedGlobalPrefixLoop.headerWrites,
    LightWeightedGlobalPrefixSetup.nb,LightWeightedGlobalPrefixSetup.workAt,prefixN_eq,
    nb,bankCodes,cut] using hs

theorem budget_preserves_header {μ ν : ℕ→ℤ} {xs : List ℤ}
    {header seed power liveHeader s p a b scale xB xC xP tB tC tP : ℕ}
    (hs : Seg μ header xs) (hsep : header+xs.length≤seed)
    (hν : ν=LightTernaryBudgetStep.changed
      (LightWeightedGlobalPrefixPrepare.seedChanged μ seed power liveHeader s)
      (seed+41) p a b scale xB xC xP tB tC tP) : Seg ν header xs :=by
  subst ν
  intro i hi
  have hk:=LightTernaryBudgetStep.changed_outside
    (LightWeightedGlobalPrefixPrepare.seedChanged μ seed power liveHeader s)
    (seed+41) p a b scale xB xC xP tB tC tP
  rw [hk (header+i) (Or.inl (by omega))]
  simp only [LightWeightedGlobalPrefixPrepare.seedChanged]
  rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
    Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  exact hs i hi

/-- The actual count write performed by SeedScore yields the exact host ABI;
no configuration header is supplied as advice to the machine. -/
theorem count_header {ν : ℕ→ℤ} (I : Input) (j : ℕ)
    (maps : Fin F→WeightedGlobalCoverGoodMaps.Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (ret : ℤ)
    (hs : Seg ν (addr I.free I.capacity 1) (emittedHeader I p m F j Q ret)) :
    Seg (Function.update ν (addr I.free I.capacity 1+104)
      ((entries (r:=j+1) maps τ I).length:ℤ)) (addr I.free I.capacity 1)
      (setup (r:=j+1) maps τ cap Q I).argv :=by
  rw [← argv_agreement maps τ cap j Q I ret]
  exact LightWeightedGlobalPrefixHeader.store_seg hs 104 _

end ThreeSum.WeightedGlobalPrefixPreparedHeader
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


