-- Prove2me | Definitions.hex_a1.hex_20.Def_WSubmissionWeightedGlobalTernaryColorPreparationLayout
-- name    : WSubmissionWeightedGlobalTernaryColorPreparationLayout
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:51:20.533668+00:00
-- url     : https://prove2.me/theorems/a120a403-38c4-5bf8-9d46-41c456e771f1
-- title:
--   W module Submission.Weighted.Global.TernaryColorPreparationLayout
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_97.hex_cb.Def_WSubmissionWeightedGlobalLightTernaryColorPreparation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

namespace ThreeSum.WeightedGlobalColorPreparationLayout
open LightWeightedGlobalColorPreparation
set_option maxHeartbeats 1000000

 theorem color_end {free n W : ℕ} (hn : 0<n) (hW : LightColorParametersCosts.width n≤W) :
    LightTernaryColorPrelude.space free n≤headerAt free n W := by
  obtain ⟨_,hc,hw⟩ := LightTernaryColorPrelude.one_band hn
  unfold LightTernaryColorPrelude.space LightColorBands.space ColorBandBounds.space
  rw [hc,hw]
  unfold LightTernaryColorPrelude.work LightTernaryColorPrelude.ce LightTernaryColorPrelude.cv
    LightTernaryColorPrelude.be LightTernaryColorPrelude.bv LightTernaryColorPrelude.ae
    LightTernaryColorPrelude.av LightTernaryColorPrelude.class2 LightTernaryColorPrelude.class1
    LightTernaryColorPrelude.class0 headerAt
  omega

 theorem matrices_before_work (free n W nA nB nC J : ℕ) :
    bMatrix free n W+nB*(J+2)≤work free n W nA nB nC J ∧
    cMatrix free n W nB J+nC*(J+2)≤work free n W nA nB nC J ∧
    oMatrix free n W nA nB nC J+nA*2^J*(J+2)≤work free n W nA nB nC J ∧
    positions free n W nA nB nC J+nA*2^J≤work free n W nA nB nC J ∧
    carry free n W nA nB nC J+2^J*(J+1)≤work free n W nA nB nC J := by
  unfold work oMatrix positions carry cMatrix bMatrix
  omega

 theorem matrix_separation (free n W nA nB nC J : ℕ) :
    bMatrix free n W+nB*(J+2)=cMatrix free n W nB J ∧
    cMatrix free n W nB J+nC*(J+2)=carry free n W nA nB nC J ∧
    carry free n W nA nB nC J+2^J*(J+1)=positions free n W nA nB nC J ∧
    positions free n W nA nB nC J+nA*2^J=oMatrix free n W nA nB nC J :=
  ⟨rfl,rfl,rfl,rfl⟩

 theorem division_space (free n W nA nB nC J U : ℕ) :
    LightTernarySignedMatrix.space (work free n W nA nB nC J) U≤arenaFree free n W nA nB nC J U ∧
    LightTernaryCarryCodes.space (work free n W nA nB nC J) (2^J)≤arenaFree free n W nA nB nC J U := by
  have hu := Nat.log_le_self 2 (3*U+1)
  have hq := Nat.log_le_self 2 (2^J+1)
  constructor
  · unfold LightTernarySignedMatrix.space LightTernarySignedRow.space LightOutputDecodeDigits.space arenaFree
    apply Nat.add_le_add_left
    calc
      _ ≤ (3*U+1)+2 := Nat.add_le_add_right hu 2
      _ ≤ _ := by nlinarith [Nat.zero_le (2^J)]
  · unfold LightTernaryCarryCodes.space LightOutputDecodeDigits.space arenaFree
    apply Nat.add_le_add_left
    calc
      _ ≤ (2^J+1)+2 := Nat.add_le_add_right hq 2
      _ ≤ _ := by nlinarith [Nat.zero_le (2^J)]

 theorem sources_before_matrix (free n W : ℕ) :
    LightTernaryColorPrelude.av free n+n≤bMatrix free n W ∧
    LightTernaryColorPrelude.bv free n+n≤bMatrix free n W ∧
    LightTernaryColorPrelude.cv free n+n≤bMatrix free n W := by
  unfold LightTernaryColorPrelude.cv LightTernaryColorPrelude.be LightTernaryColorPrelude.bv
    LightTernaryColorPrelude.ae LightTernaryColorPrelude.av LightTernaryColorPrelude.class2
    LightTernaryColorPrelude.class1 LightTernaryColorPrelude.class0 bMatrix headerAt
  omega

end ThreeSum.WeightedGlobalColorPreparationLayout
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


