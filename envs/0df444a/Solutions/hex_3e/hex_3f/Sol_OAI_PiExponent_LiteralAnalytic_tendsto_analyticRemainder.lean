-- Prove2me | solution 1 for OAI.PiExponent.LiteralAnalytic.tendsto_analyticRemainder
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-13T15:15:25.357238+00:00
-- url     : https://prove2.me/submissions/e6449736-0a0a-4f07-9d3f-ca2fabb9b5db

import Definitions.hex_04.hex_00.Def_OAI_NumberTheory_PiExponent_Analysis_AnalyticAggregate_RemainderData
import Theorems.hex_83.hex_4f.Thm_OAI_PiExponent_LiteralAnalytic_tendsto_collisionRemainder
import Theorems.hex_5b.hex_e4.Thm_OAI_PiExponent_LiteralAnalytic_tendsto_translationLogTerm

open scoped BigOperators Topology
open Filter
open OAI.PiExponent OAI.PiExponent.DeterminantContradiction OAI.PiExponent.LiteralAnalytic

theorem solution {nu : ℝ} (d : FixedData nu) :
    Tendsto (analyticRemainder d) atTop (𝓝 0) := by
  have h₁ := OAI.PiExponent.LiteralAnalytic.tendsto_collisionRemainder d
  have h₂ := OAI.PiExponent.LiteralAnalytic.tendsto_translationLogTerm d
  change Tendsto (fun H : ℝ =>
    Collision.collisionRemainder (actualRowCount d H) H +
      Real.log (translationTermCount d.m d.v0 H : ℝ) / H) atTop (𝓝 0)
  simpa using h₁.add h₂
