-- Prove2me | Definitions.hex_01.hex_07.Def_WSubmissionWeightedGlobalTernaryColoredFinalCall
-- name    : WSubmissionWeightedGlobalTernaryColoredFinalCall
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:03:31.590702+00:00
-- url     : https://prove2.me/theorems/01079bb2-35df-559e-94bb-8845f42cb802
-- title:
--   W module Submission.Weighted.Global.TernaryColoredFinalCall
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_36.hex_58.Def_WSubmissionWeightedGlobalTernaryColoredPostABI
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
namespace ThreeSum.WeightedGlobalColoredFinalCall
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaPostSelection
open LightOriginalSurvivors LightOriginalSurvivorPair TernaryExtensionEncoding
open WeightedGlobalCoverGoodMaps LightWeightedGlobalPostSelection WeightedGlobalArenaPostCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {p m F r J : ℕ} [Fact p.Prime]

theorem final_call {lim : Limits} {d M n Hdet K : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (I : Input) (U radix nA aBase bBase cBase q L : ℕ)
    (H : (TernarySignedReduction.Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p))
    (A B C : ℕ→ℤ) (keysB keysC : ℕ→ℕ) (μ : ℕ→ℤ)
    (G : Guards (r := r) maps τ cap Q (selectedInput I U radix nA H A B C keysB keysC)
      lim (d+2) M n U Hdet I.nB I.nC)
    (R : LightWeightedGlobalPreparedPostSelection.Inputs
      (WeightedGlobalArenaCleanupLayout.layout I.free I.capacity aBase nA bBase I.nB cBase I.nC q L)
      lim (d+3) U L μ A B C keysB keysC)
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
      (fun j i => TernarySignedLayout.feature (TernarySignedReduction.rightRaw U radix J (C j)) i)=0)
    (pre suffix : Program) (loc : ℕ→ℤ) (header host : ℕ)
    (hloc5 : loc 5=(header : ℤ)) (hloc6 : loc 6=(I.free : ℤ))
    (hloc7 : loc 7=(I.capacity : ℤ)) (hloc10 : loc 10=(host : ℤ))
    (hloc12 : loc 12=(q : ℤ)) (hloc14 : loc 14=(L : ℤ))
    (hheader : Seg μ header [(aBase : ℤ),nA,bBase,I.nB,cBase,I.nC])
    (hheaderSpace : header+6≤lim.space) (hhostSpace : host+106≤lim.space)
    (hcapacity : 106≤I.capacity)
    (hhost : ∀i<106,i≠11→i≠34→μ (host+i)=
      (LightWeightedGlobalCompactReporter.zeroCounts (setup (r := r) maps τ cap Q
        (selectedInput I U radix nA H A B C keysB keysC))).argv.getD i 0) :
    let I' := selectedInput I U radix nA H A B C keysB keysC
    let S := setup (r := r) maps τ cap Q I'
    let c := WeightedGlobalArenaCleanupLayout.layout I.free I.capacity aBase nA bBase I.nB cBase I.nC q L
    let post := LightWeightedGlobalPreparedPostSelection.closedProgram
      S.left.xs S.left.ys S.left.zs S.right.xs S.right.ys S.right.zs Hdet
    Ends lim (ReportingHostRelocation.program pre post++suffix) d
      (.call (pre.length+(139*(TernaryMomentSchedule.channels (2*Hdet+1)).length+24))
        LightWeightedGlobalColoredSolver.postArgs 0) ⟨loc,μ⟩
      ((LightWeightedGlobalColoredSolver.postArgs.map Expr.cost).sum+2+
        LightWeightedGlobalPreparedPostSelection.time S Hdet c keysB keysC)
      (fun σ=>σ.loc 0=(if ∃i<nA,∃j<I.nB,∃k<I.nC,C k=A i+B j then 1 else 0 : ℤ) ∧
        Kept μ σ.mem (addr I.free I.capacity 6)) := by
  let I' := selectedInput I U radix nA H A B C keysB keysC
  let S := setup (r := r) maps τ cap Q I'
  let c := WeightedGlobalArenaCleanupLayout.layout I.free I.capacity aBase nA bBase I.nB cBase I.nC q L
  have hh := WeightedGlobalArenaFinalSolver.meets maps τ cap Q I U radix nA aBase bBase cBase q L H
    A B C keysB keysC μ G R Meta hcover hA hB hC hb hp hcap hkB hkC hsupport hzero
  dsimp only at hh
  rw [LightWeightedGlobalPreparedPostSelection.program_eq_closed] at hh
  have hrun := (ReportingHostRelocation.meets hh pre).append suffix
  have hvalues := WeightedGlobalColoredPostABI.post_values S loc μ header host I.free I.capacity
    aBase nA bBase I.nB cBase I.nC q L hloc5 hloc6 hloc7 hloc10 hloc12 hloc14 hheader hhost
    rfl rfl rfl rfl
  have hfinish := G.hend
  change finish I.free I.capacity≤lim.space at hfinish
  have hhA := R.beforeA
  have hhB := R.beforeB
  have hhC := R.beforeC
  have hhq := R.histBeforeHist
  have hhL := R.powerBeforeHist
  dsimp [WeightedGlobalArenaCleanupLayout.layout] at hhA hhB hhC hhq hhL
  have hbounds : aBase≤lim.space ∧ nA≤lim.space ∧ bBase≤lim.space ∧ cBase≤lim.space ∧
      q≤lim.space ∧ L≤lim.space := by
    simp only [finish,slots,addr] at hfinish hhA hhB hhC hhq hhL
    omega
  have hsafe := WeightedGlobalColoredPostABI.post_safe loc μ header host I.free I.capacity aBase nA
    bBase I.nB cBase I.nC q L hloc5 hloc6 hloc7 hloc10 hloc12 hloc14 hheader
    hheaderSpace hhostSpace hcapacity hfinish G.counts hbounds.1 hbounds.2.1 hbounds.2.2.1
    hbounds.2.2.2.1 hbounds.2.2.2.2.1 hbounds.2.2.2.2.2 G.hw
  simp only [LightWeightedGlobalPreparedPostSelection.libraries_length] at hrun
  apply Ends.callLast hrun (ha := ⟨hsafe,hvalues⟩) (hd := by have := R.hd; omega) (hT := le_rfl)
  intro ret ν hret
  exact ⟨by simpa using hret.1,hret.2⟩

end ThreeSum.WeightedGlobalColoredFinalCall
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


