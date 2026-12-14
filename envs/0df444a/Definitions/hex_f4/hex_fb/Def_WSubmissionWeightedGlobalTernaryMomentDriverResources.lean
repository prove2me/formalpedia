-- Prove2me | Definitions.hex_f4.hex_fb.Def_WSubmissionWeightedGlobalTernaryMomentDriverResources
-- name    : WSubmissionWeightedGlobalTernaryMomentDriverResources
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:37:03.438674+00:00
-- url     : https://prove2.me/theorems/f4fb1b70-f201-595e-877d-5d0aa737d73d
-- title:
--   W module Submission.Weighted.Global.TernaryMomentDriverResources
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_45.hex_0b.Def_WSubmissionWeightedGlobalLightTernaryCertifiedMomentDriver
import Definitions.hex_d1.hex_b4.Def_WSubmissionWeightedGlobalTernaryNativePairMoments
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! A pure resource certificate for the complete actual reporting driver. -/
noncomputable section
namespace ThreeSum.LightWeightedGlobalCertifiedMomentDriver
open Light TernaryMomentSchedule LightWeightedGlobalMomentChannelFactory

structure Resources {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (lim : Limits) (d originalB originalC matrix terms a b U W : ℕ)
    (μ : ℕ→ℤ) (B C : ℕ→ℤ) : Prop where
  hseed : ∀ k<terms, ∀ j≤k,
      WeightedSourceCountExecutionFactory.Seed S lim (d+2) S.left.weightBase μ
        (leftWeights k j B) (rightWeights k j C)
  himmutable : WeightedSourceCountExecutionFactory.Immutable S matrix
  hw : (lim.space : ℤ)≤lim.word
  hd : d+2<lim.depth
  hBspace : originalB+S.left.NL≤matrix
  hCspace : originalC+S.right.NL≤matrix
  hwindow : matrix+terms*S.front.count≤S.left.weightBase
  hleft : S.left.weightBase+S.left.NL≤S.right.weightBase
  hright : S.right.weightBase+S.right.NL≤lim.space
  houtBefore : S.left.weightBase≤S.front.dst
  hout : S.front.dst+S.front.count≤lim.space
  hleftSpace : S.left.weightBase≤lim.space
  hB : ∀ i<S.left.NL, μ (originalB+i)=B i
  hC : ∀ i<S.right.NL, μ (originalC+i)=C i
  hBabs : ∀ i<S.left.NL, |B i|≤(U : ℤ)
  hCabs : ∀ i<S.right.NL, |C i|≤(U : ℤ)
  hscore : ∀ k<terms, ∀ j≤k, ∀ i<S.front.count, |score S B C k j i|≤(W : ℤ)
  hleftWord : ∀ k<terms, ∀ j≤k,
      max (U : ℤ) (2*((k.choose j : ℤ)+1)*((U : ℤ)+2)^j)≤lim.word
  hrightWord : ∀ k<terms, ∀ j≤k, max (U : ℤ) (2*((U : ℤ)+1)^(k-j))≤lim.word
  haddWord : 2*(((channels terms).length*W : ℕ) : ℤ)≤lim.word
  htermsWord : (terms : ℤ)≤lim.word
  hargsWord : ∀ z∈LightWeightedGlobalMomentChannelFactory.args S originalB originalC matrix, |z|≤lim.word
  hleftHom : ∀ pair∈S.left.records, WeightedGlobalBank.rank (S.front.E.word (S.left.key pair.2))=a
  hrightHom : ∀ pair∈S.right.records, WeightedGlobalBank.rank (S.front.E.word (S.right.key pair.2))=b
  hQ : ∀ i<S.front.count, WeightedGlobalBank.rank (S.front.Q i)=a+b

theorem Resources.run {N d originalB originalC matrix terms a b U W : ℕ}
    {S : WeightedSourceCountExecutionFactory.Setup N} {lim : Limits}
    {μ : ℕ→ℤ} {B C : ℕ→ℤ}
    (H : Resources S lim d originalB originalC matrix terms a b U W μ B C) :
    Meets lim (program S terms) (139*(channels terms).length+1) d
      (LightWeightedGlobalMomentChannelFactory.args S originalB originalC matrix) μ (time S terms)
      (fun _ ν => (∀ k<terms, ∀ i<S.front.count,
        ν (matrix+k*S.front.count+i)=∑ p : WeightedGlobalNativePairMoments.Pair S i,
          WeightedGlobalNativePairMoments.mass S i p*WeightedGlobalNativePairMoments.mode B C p^k) ∧
        Kept μ ν matrix) := by
  have hh := meets S μ B C
    H.hseed H.himmutable H.hw H.hd H.hBspace H.hCspace H.hwindow H.hleft H.hright H.houtBefore H.hout H.hleftSpace H.hB H.hC H.hBabs H.hCabs H.hscore H.hleftWord H.hrightWord H.haddWord H.htermsWord H.hargsWord H.hleftHom H.hrightHom H.hQ
  apply hh.mono le_rfl
  rintro r ν ⟨hm,hkeep⟩
  refine ⟨?_,hkeep⟩
  intro k hk i hi
  rw [hm k hk i hi,WeightedGlobalNativePairMoments.channel_sum]

end ThreeSum.LightWeightedGlobalCertifiedMomentDriver
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


