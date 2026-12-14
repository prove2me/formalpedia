-- Prove2me | Definitions.hex_03.hex_7d.Def_WSubmissionWeightedGlobalTernaryArenaCandidateGuardAllocation
-- name    : WSubmissionWeightedGlobalTernaryArenaCandidateGuardAllocation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:34:41.450641+00:00
-- url     : https://prove2.me/theorems/037df943-55a7-5065-8122-ac56d0453c50
-- title:
--   W module Submission.Weighted.Global.TernaryArenaCandidateGuardAllocation
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_9d.hex_be.Def_WSubmissionWeightedGlobalTernaryArenaCandidateGuard
import Definitions.hex_cb.hex_41.Def_WSubmissionWeightedGlobalTernaryArenaAllocationResources
import Definitions.hex_5d.hex_aa.Def_WSubmissionWeightedGlobalTernaryArenaPrimitiveBounds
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
namespace ThreeSum.WeightedGlobalArenaCandidateGuardAllocation
open Light WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaLayout
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaPrefixFootprints
open WeightedGlobalArenaAllocation LightWeightedGlobalSeedScoreFactory
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 6000000

/-- The fixed arena hardware need discharges every primitive candidate
resource guard, including the actual number of menu seeds. -/
theorem resources {lim : Limits} {depth K H M b drift scale n U seed positionCap : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Alloc : Allocation maps τ cap M b K H drift scale)
    (I : Input) (A : Inputs) (D : Data (config p r I A seed))
    (hok : (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim I.free depth)
    (hcap : I.capacity=capacity Alloc.D Alloc.E (n+U))
    (hr : r≤Nat.clog M (n^2)) (hJ : A.J=LightWeightedGlobalDimensions.J M b n U)
    (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hpos : positionCap≤n) (hB : D.bB<p) (hC : D.bC<p) (hOut : D.bO<p)
    (hseed : seed<(p^(LightWeightedGlobalDimensions.dim M b p K n U))^2) :
    WeightedGlobalArenaCandidateGuard.Resources (lim := lim) (depth := depth)
      (positionCap := positionCap) maps τ I A D := by
  have HC : Fits I.capacity (numbers maps τ cap M b K H drift scale n U r) := by
    rw [hcap]
    exact Alloc.fits n U r hr
  obtain ⟨hend,hword,hdepth,hspace⟩ := WeightedGlobalArenaAllocationResources.ok Alloc hok
  rw [←hcap] at hend hword hdepth
  obtain ⟨_,_,hrequest,hcoord,hcatalog,hhist,hwanted,hdivide⟩ :=
    WeightedGlobalArenaPrimitiveBounds.spatial (r := r) maps τ cap M b K H drift scale I A n U
      hJ hnB hnC hO HC
  have hprim := WeightedGlobalArenaPrimitiveBounds.word_bound maps τ cap M b K H drift scale
    I A seed positionCap n U D hJ hnB hnC hpos hB hC hOut
  have hprimWord : (WeightedGlobalArenaSeedPrimitiveGuards.word maps τ I A seed positionCap D : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr (hprim.trans HC.sourceWord)).trans hword
  have hrC : r≤I.capacity := by
    have hh := HC.depth
    dsimp only [numbers] at hh
    omega
  have hseeds := WeightedGlobalArenaAllocationResources.menu_square Alloc n U r hr
  rw [←hcap] at hseeds
  exact ⟨hrequest,hcoord,hcatalog,hhist,hwanted,hdivide,hprimWord,by omega,
    hseed.trans_le hseeds⟩

/-- The span commit stores only the digit restriction and fits the next
prefix catalog in one padded slot. -/
theorem new_span (maps : Fin F→Weight m p) (τ cap M b K H drift scale n U : ℕ)
    (I : Input) (A : Inputs) (hr : 0<r)
    (hJ : A.J=LightWeightedGlobalDimensions.J M b n U)
    (HC : Fits I.capacity (numbers maps τ cap M b K H drift scale n U r)) :
    A.J*p^(r-1)*p≤I.capacity := by
  have hh := HC.spanCells
  dsimp only [numbers] at hh
  have he : r-1+1=r := by omega
  rw [mul_assoc,←pow_succ,he]
  rw [hJ,mul_comm]
  exact hh

end ThreeSum.WeightedGlobalArenaCandidateGuardAllocation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


