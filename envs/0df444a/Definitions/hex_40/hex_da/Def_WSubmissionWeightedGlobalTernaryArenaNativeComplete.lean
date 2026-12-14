-- Prove2me | Definitions.hex_40.hex_da.Def_WSubmissionWeightedGlobalTernaryArenaNativeComplete
-- name    : WSubmissionWeightedGlobalTernaryArenaNativeComplete
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:25:25.895932+00:00
-- url     : https://prove2.me/theorems/40daba43-8a3f-5df0-ba70-063bf0f7221c
-- title:
--   W module Submission.Weighted.Global.TernaryArenaNativeComplete
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_10.hex_8c.Def_WSubmissionWeightedGlobalTernaryArenaSourceCertificate
import Definitions.hex_e3.hex_91.Def_WSubmissionWeightedGlobalTernaryArenaQueryModel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaNativeComplete
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps TernarySignedReduction
open WeightedGlobalArenaSourceSetup TernaryExtensionEncoding WeightedGlobalNativeRequesterCoverage
variable {p m F r J : ℕ} [Fact p.Prime]
set_option maxHeartbeats 4000000

def input (I : Input) (U radix nA : ℕ)
    (H : (Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p))
    (A B C : ℕ→ℤ) : Input :=
  { I with
    leftInput := fun j => (coefficientCode (sourceLeft H U radix (B j)) : ℤ)
    rightInput := fun k => (coefficientCode (sourceRight H U radix (C k)) : ℤ)
    targets := target H U radix A
    positions := position J
    requesterCount := nA*2^J }

def originalPosition (maps : Fin F→Weight m p) (τ : ℕ) (I : Input) : ℕ→ℕ :=
  fun i => (TernaryWantedBatchIndex.get (entries (r := r) maps τ I) i).1

/-- Unconditional finite correctness of the actual canonical native
representation, for every admissible original colored input and every row map.
Only the local family's genuine cover property and digit capacity are used. -/
theorem complete (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (U radix nA : ℕ)
    (H : (Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p)) (A B C : ℕ→ℤ)
    (hcover : ∀a b : ZMod p, ∃i, WeightedGlobalCoverFrequency.Covers m p cap τ (maps i) (a,b))
    (hA : ∀i<nA, |A i|≤(U : ℤ)) (hB : ∀j<I.nB, |B j|≤(U : ℤ))
    (hC : ∀k<I.nC, |C k|≤(U : ℤ)) (hcap : 4*U<radix^J) :
    let I' := input I U radix nA H A B C
    let S := setup (r := r) maps τ cap Q I'
    (∃i<S.front.count, ∃pair : WeightedGlobalNativePairMoments.Pair S i,
      WeightedGlobalNativePairMoments.mode B C pair=A (originalPosition (r := r) maps τ I' i)) ↔
      ∃i<nA, ∃j<I.nB, ∃k<I.nC, C k=A i+B j := by
  let I' := input I U radix nA H A B C
  let S := setup (r := r) maps τ cap Q I'
  have hqueries : WeightedGlobalNativeCompleteFrontend.Queries S maps τ U radix H A nA
      (originalPosition (r := r) maps τ I') := by
    refine ⟨rfl,?_,?_,?_⟩
    · intro i hi; rfl
    · intro i hi; exact WeightedGlobalArenaQueryModel.setup_address hi
    · intro i hi; rfl
  exact WeightedGlobalNativeCompleteFrontend.complete S maps cap τ hcover H A B C
    (originalPosition (r := r) maps τ I')
    (WeightedGlobalArenaSourceCertificate.sources maps τ cap Q I') hqueries
    (by intros; rfl) (by intros; rfl) hA hB hC hcap

end ThreeSum.WeightedGlobalArenaNativeComplete
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


