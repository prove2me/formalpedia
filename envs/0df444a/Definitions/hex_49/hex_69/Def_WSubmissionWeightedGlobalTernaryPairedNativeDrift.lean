-- Prove2me | Definitions.hex_49.hex_69.Def_WSubmissionWeightedGlobalTernaryPairedNativeDrift
-- name    : WSubmissionWeightedGlobalTernaryPairedNativeDrift
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:41:07.765877+00:00
-- url     : https://prove2.me/theorems/496989d0-1f33-54b8-9c28-e86a3fab53a4
-- title:
--   W module Submission.Weighted.Global.TernaryPairedNativeDrift
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_48.hex_81.Def_WSubmissionWeightedGlobalTernaryOversizeOverhead
import Definitions.hex_66.hex_ea.Def_WSubmissionThreeSumTernaryPairedRecurrence
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! A deliberately generous exact integer margin. Once `(9F)^4≤M`,
the oversized native field gives enough contraction to pay the complete
initial paired score, including original carry choices and logarithmic
minor factors. -/

namespace ThreeSum.WeightedGlobalPairedNativeDrift

theorem native_power_lower (K M R S p : ℕ) (hS : M≤S^K)
    (hp : M*R*S^2≤p^2) :
    M^(K+2)*R^K≤p^(2*K) := by
  have hs2 := Nat.pow_le_pow_left hS 2
  have hpK := Nat.pow_le_pow_left hp K
  have he : (S^K)^2=(S^2)^K := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm K 2]
  calc
    _ = (M^K*R^K)*M^2 := by rw [pow_add]; ring
    _ ≤ (M^K*R^K)*(S^K)^2 := Nat.mul_le_mul_left _ hs2
    _ = (M*R*S^2)^K := by rw [he,mul_pow,mul_pow]
    _ ≤ (p^2)^K := hpK
    _ = _ := by rw [←pow_mul]

theorem paired_native_drift (K M R S p F : ℕ)
    (hS : M≤S^K) (hp : M*R*S^2≤p^2) (hF : (9*F)^4≤M) :
    (9*F*M*R^K)^4*M^(4*K+3)≤(p^(2*K))^4 := by
  have hlower := native_power_lower K M R S p hS hp
  calc
    _ = (9*F)^4*M^(4*K+7)*R^(4*K) := by
      rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm K 4]
      have hm : M^4*M^(4*K+3)=M^(4*K+7) := by
        rw [←pow_add]
        congr 1
        omega
      calc
        _ = (9*F)^4*(M^4*M^(4*K+3))*R^(4*K) := by ring
        _ = _ := by rw [hm]
    _ ≤ M*M^(4*K+7)*R^(4*K) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF)
    _ = (M^(K+2)*R^K)^4 := by
      rw [mul_pow,←pow_mul,←pow_mul]
      have hm : M*M^(4*K+7)=M^((K+2)*4) := by
        rw [←pow_succ']
        congr 1
        ring
      rw [hm]
      congr 1
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_left hlower 4

end ThreeSum.WeightedGlobalPairedNativeDrift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


