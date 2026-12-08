-- Prove2me | solution 4 for MarkovProcess.ContinuousPath.survivalSet_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:05.379485+00:00
-- url     : https://prove2.me/submissions/388733e6-bce5-47e4-9289-db67ae176be7

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
theorem solution :
    {t : ℝ | ((Real.toNNReal t : NNReal) : ℝ≥0∞) < ⊤} ∩ Set.Ioi 0 = Set.Ioi 0 := by
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp)
  | (dsimp; try rfl; try simp)
  | ring
  | omega
  | grind
  | aesop
