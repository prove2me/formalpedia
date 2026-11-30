-- Prove2me | Definitions.hex_dc.hex_fd.Def_SourceProof_787258a2e8bb48fa01d3984c
-- name    : SourceProof_787258a2e8bb48fa01d3984c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:39:11.020875+00:00
-- url     : https://prove2.me/theorems/dcfd8eb7-969f-4e0d-90d5-71ab0fdaff6c
-- title:
--   Source proof: lp Norm congr
-- statement:
--   This module preserves the source proof of lp Norm congr in the Analysis development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Analysis.lean#L44-L47

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm


@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

attribute [simp] convex_empty
attribute [simp] convex_univ

theorem _root_.Prove2MeSourceProof.h_787258a2e8bb48fa01d3984c {α ε : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α}
    [NormedAddCommGroup ε] {f g : α → ε} (hfg : f =ᵐ[μ] g) :
    lpNorm f p μ = lpNorm g p μ := by
  rw [lpNorm, lpNorm, eLpNorm_congr_ae hfg]
  by_cases h : AEStronglyMeasurable f μ
  · rw [if_pos h, if_pos (h.congr hfg)]
  · rw [if_neg h, if_neg (fun hg ↦ h (hg.congr hfg.symm))]


