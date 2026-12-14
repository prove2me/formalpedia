-- Prove2me | Definitions.hex_e7.hex_f4.Def_WSubmissionThreeSumLightTernaryMomentChannels
-- name    : WSubmissionThreeSumLightTernaryMomentChannels
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:51:22.831372+00:00
-- url     : https://prove2.me/theorems/e7f4e8d1-a1e3-5355-ab4d-8889d59151a4
-- title:
--   W module Submission.ThreeSum.LightTernaryMomentChannels
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_43.hex_c0.Def_WSubmissionThreeSumLightTernaryScalarChannel
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Literal original B/C power-and-binomial source weight initializers. -/
namespace ThreeSum.LightTernaryMomentChannels
open Light LightFixedArithmetic TernaryWeightChannels

theorem powerCircuit_bound (e : Circuit) (k : ℕ) (U : ℤ) :
    (powerCircuit e k).bound U=2*(e.bound U)^k := by
  induction k with
  | zero => norm_num [powerCircuit,Circuit.bound]
  | succ k ih => simp only [powerCircuit,Circuit.bound,ih,pow_succ]; ring

theorem left_bound (k j : ℕ) (U : ℤ) :
    (leftMoment k j).bound U=2*((k.choose j : ℤ)+1)*(U+2)^j := by
  simp only [leftMoment,Circuit.bound,powerCircuit_bound,Int.abs_natCast]
  ring

theorem right_bound (k j : ℕ) (U : ℤ) :
    (rightMoment k j).bound U=2*(U+1)^(k-j) := by
  simp only [rightMoment,scalarPower,powerCircuit_bound,Circuit.bound]

variable {lim : Limits} {P : Program} {d : ℕ}

theorem left_meets {k j p src n dst U : ℕ}
    (hmain : P[p]?=some (LightTernaryScalarChannel.body (leftMoment k j)))
    (μ : ℕ→ℤ) (B : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hsrc : src+n≤lim.space) (hdst : dst+n≤lim.space)
    (hsep : LightArray.SourceSafe src dst n)
    (hread : ∀ i<n, μ (src+i)=B i) (hB : ∀ i<n, |B i|≤(U : ℤ))
    (hword : max (U : ℤ) (2*((k.choose j : ℤ)+1)*((U : ℤ)+2)^j)≤lim.word) :
    Meets lim P p d [src,n,dst] μ (LightTernaryScalarChannel.time (leftMoment k j) n)
      (fun _ ν => (∀ i<n, ν (dst+i)=(k.choose j : ℤ)*(-(B i))^j) ∧ SameOutside μ ν dst n) := by
  have hh : max (U : ℤ) ((leftMoment k j).bound U)≤lim.word := by rwa [left_bound]
  simpa only [leftMoment_eval] using LightTernaryScalarChannel.meets (leftMoment k j)
    hmain μ B hw hsrc hdst hsep hread hB hh

theorem right_meets {k j p src n dst U : ℕ}
    (hmain : P[p]?=some (LightTernaryScalarChannel.body (rightMoment k j)))
    (μ : ℕ→ℤ) (C : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hsrc : src+n≤lim.space) (hdst : dst+n≤lim.space)
    (hsep : LightArray.SourceSafe src dst n)
    (hread : ∀ i<n, μ (src+i)=C i) (hC : ∀ i<n, |C i|≤(U : ℤ))
    (hword : max (U : ℤ) (2*((U : ℤ)+1)^(k-j))≤lim.word) :
    Meets lim P p d [src,n,dst] μ (LightTernaryScalarChannel.time (rightMoment k j) n)
      (fun _ ν => (∀ i<n, ν (dst+i)=(C i)^(k-j)) ∧ SameOutside μ ν dst n) := by
  have hh : max (U : ℤ) ((rightMoment k j).bound U)≤lim.word := by rwa [right_bound]
  simpa only [rightMoment_eval] using LightTernaryScalarChannel.meets (rightMoment k j)
    hmain μ C hw hsrc hdst hsep hread hC hh

/-- Original-position gathering in the weighted bank reads initialized
weights, including repeated source-word occurrences. -/
theorem initialized_weight_gather {μ : ℕ→ℤ} {dst originalCount count : ℕ}
    (weight : ℕ→ℤ) (originalPosition : ℕ→ℕ)
    (hinit : ∀ i<originalCount, μ (dst+i)=weight i)
    (hpos : ∀ i<count, originalPosition i<originalCount) :
    ∀ i<count, μ (dst+originalPosition i)=weight (originalPosition i) := by
  intro i hi
  exact hinit _ (hpos i hi)

end ThreeSum.LightTernaryMomentChannels
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


