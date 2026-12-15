-- Prove2me | Definitions.hex_6a.hex_82.Def_WSubmissionWeightedGlobalTernaryArenaFinalSolver
-- name    : WSubmissionWeightedGlobalTernaryArenaFinalSolver
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:01:55.430135+00:00
-- url     : https://prove2.me/theorems/6a825d2f-640f-5a1e-b561-3ed32cef5ee9
-- title:
--   W module Submission.Weighted.Global.TernaryArenaFinalSolver
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_cf.hex_d0.Def_WSubmissionWeightedGlobalTernaryArenaPostCertificate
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
namespace ThreeSum.WeightedGlobalArenaFinalSolver
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaPostSelection
open LightOriginalSurvivors LightOriginalSurvivorPair TernaryExtensionEncoding
open WeightedGlobalCoverGoodMaps LightWeightedGlobalPostSelection WeightedGlobalArenaPostCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {p m F r J : ℕ} [Fact p.Prime]

/-- The closed actual final solver, including histogram construction, original
collision cleanup, real compaction, all signed channels and determinant detection.
No execution callback or semantic source/correctness certificate is an input. -/
theorem meets {lim : Limits} {d M n Hdet K : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (I : Input) (U radix nA aBase bBase cBase q L : ℕ)
    (H : (TernarySignedReduction.Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p))
    (A B C : ℕ→ℤ) (keysB keysC : ℕ→ℕ) (μ : ℕ→ℤ)
    (G : Guards (r := r) maps τ cap Q (selectedInput I U radix nA H A B C keysB keysC)
      lim (d+1) M n U Hdet I.nB I.nC)
    (R : LightWeightedGlobalPreparedPostSelection.Inputs
      (WeightedGlobalArenaCleanupLayout.layout I.free I.capacity aBase nA bBase I.nB cBase I.nC q L)
      lim (d+2) U L μ A B C keysB keysC)
    (Meta : WeightedGlobalArenaPostMemory.Metadata (r := r) maps τ
      (selectedInput I U radix nA H A B C keysB keysC) μ)
    (hcover : ∀a b : ZMod p, ∃i, WeightedGlobalCoverFrequency.Covers m p cap τ (maps i) (a,b))
    (hA : ∀i<nA,|A i|≤(U : ℤ)) (hB : ∀j<I.nB,|B j|≤(U : ℤ))
    (hC : ∀j<I.nC,|C j|≤(U : ℤ))
    (hb : 1<radix) (hp : 2*radix<p) (hcap : 4*U<radix^J)
    (hkB : ∀j<I.nB,keysB j=coefficientCode (WeightedGlobalNativeRequesterCoverage.sourceLeft H U radix (B j)))
    (hkC : ∀j<I.nC,keysC j=coefficientCode (WeightedGlobalNativeRequesterCoverage.sourceRight H U radix (C j)))
    (hsupport : 2*p^K≤Hdet)
    (hzero : WeightedGlobalNativeTensorScore.pairedPotential
      (setup (r := r) maps τ cap Q (WeightedGlobalArenaNativeComplete.input I U radix nA H A B C)) K J
      (fun j i => TernarySignedLayout.feature (TernarySignedReduction.leftRaw U radix J (B j)) i)
      (fun j i => TernarySignedLayout.feature (TernarySignedReduction.rightRaw U radix J (C j)) i)=0) :
    let I' := selectedInput I U radix nA H A B C keysB keysC
    let S := setup (r := r) maps τ cap Q I'
    let c := WeightedGlobalArenaCleanupLayout.layout I.free I.capacity aBase nA bBase I.nB cBase I.nC q L
    Meets lim (LightWeightedGlobalPreparedPostSelection.program S Hdet)
      (LightWeightedGlobalPreparedPostSelection.libraries S Hdet).length d
      (LightWeightedGlobalPreparedPostSelection.args S c (addr I.free I.capacity 26) (addr I.free I.capacity 25)) μ
      (LightWeightedGlobalPreparedPostSelection.time S Hdet c keysB keysC)
      (fun ret ν => ret=(if ∃i<nA,∃j<I.nB,∃k<I.nC,C k=A i+B j then 1 else 0 : ℤ) ∧
        Kept μ ν (addr I.free I.capacity 6)) := by
  let I' := selectedInput I U radix nA H A B C keysB keysC
  let S := setup (r := r) maps τ cap Q I'
  let c := WeightedGlobalArenaCleanupLayout.layout I.free I.capacity aBase nA bBase I.nB cBase I.nC q L
  apply LightWeightedGlobalPreparedPostSelection.meets S c μ A B C keysB keysC
    (WeightedGlobalArenaNativeComplete.originalPosition (r := r) maps τ I') R
  intro ν hPowers hcB hcC hkeep hRest
  have hL : L+1≤I.capacity := by
    have hh := R.powerBeforeHist
    dsimp [WeightedGlobalArenaCleanupLayout.layout] at hh
    unfold addr at hh
    omega
  have hq : q≤I.capacity := by
    have hh := R.histBeforeHist
    dsimp [WeightedGlobalArenaCleanupLayout.layout] at hh
    unfold addr at hh
    omega
  have hlo : addr I.free I.capacity 9≤I'.prefixFree := by
    have hh := G.bankLo
    change addr I.free I.capacity 11≤I.prefixFree at hh
    change addr I.free I.capacity 9≤I.prefixFree
    unfold addr at *
    omega
  have Mν := Meta.after_preparation hL hq hlo hRest
  exact WeightedGlobalArenaPostCertificate.certificate maps τ cap Q I U radix nA aBase bBase cBase q L
    H A B C keysB keysC ν G Mν hcover hA hB hC hb hp hcap hkB hkC hsupport hzero

end ThreeSum.WeightedGlobalArenaFinalSolver
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


