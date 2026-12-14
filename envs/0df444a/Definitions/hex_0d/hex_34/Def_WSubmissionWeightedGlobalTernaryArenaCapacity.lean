-- Prove2me | Definitions.hex_0d.hex_34.Def_WSubmissionWeightedGlobalTernaryArenaCapacity
-- name    : WSubmissionWeightedGlobalTernaryArenaCapacity
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:46:40.221465+00:00
-- url     : https://prove2.me/theorems/0d341bd5-56f6-5b99-9b58-f1c386203e29
-- title:
--   W module Submission.Weighted.Global.TernaryArenaCapacity
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_01.hex_1f.Def_WSubmissionWeightedGlobalTernaryArenaLayout
import Definitions.hex_9a.hex_25.Def_WSubmissionThreeSumApspLangTasks
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! A proved polynomial need is realized by one fixed arena capacity with
runtime capacity base n+U, including repeated original inputs. -/
namespace ThreeSum.WeightedGlobalArenaCapacity
open Light WeightedGlobalArenaLayout

theorem polyBound_le_capacity (s k n U : ℕ) :
    polyBound s k [n,U]≤capacity (2^s) (2*k) (n+U) := by
  have hmul := Nat.mul_le_mul (show n+1≤n+U+1 by omega)
    (show U+1≤n+U+1 by omega)
  calc
    _=2^s*((n+1)*(U+1))^k := by simp [polyBound]
    _≤2^s*((n+U+1)*(n+U+1))^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmul k)
    _=2^s*(n+U+1)^(2*k) := by rw [← pow_two,← pow_mul]
    _≤_ := by unfold capacity; gcongr; omega

theorem exists_capacity {need : ℕ→ℕ→Need} (h : PolyNeed need) :
    ∃ D E : ℕ, ∀ n U,
      (need n U).word≤capacity D E (n+U) ∧
      (need n U).cells≤capacity D E (n+U) ∧
      (need n U).depth≤capacity D E (n+U) := by
  obtain ⟨s,k,h⟩ := h
  refine ⟨2^s,2*k,?_⟩
  intro n U
  have hb := polyBound_le_capacity s k n U
  exact ⟨(h n U).1.trans hb,(h n U).2.1.trans hb,(h n U).2.2.trans hb⟩

end ThreeSum.WeightedGlobalArenaCapacity
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


