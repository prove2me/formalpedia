-- Prove2me | Definitions.hex_eb.hex_18.Def_SourceProof_c8a4cba9ba203033e68616b0
-- name    : SourceProof_c8a4cba9ba203033e68616b0
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:44:07.044166+00:00
-- url     : https://prove2.me/theorems/eb18ff1c-3820-580b-bfc3-b172accabe44
-- title:
--   Source proof: rpow i Sup
-- statement:
--   This module preserves the source proof of rpow i Sup in the ENNReal development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L37-L47

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

namespace ENNReal

theorem _root_.Prove2MeSourceProof.h_c8a4cba9ba203033e68616b0 {ι : Type*} (f : ι → ℝ≥0∞) {x : ℝ} (hx : 0 < x) :
    (⨆ i, f i) ^ x = ⨆ i, (f i) ^ x :=
  letI g : ℝ≥0∞ ≃o ℝ≥0∞ :=
    {
      toFun a := a ^ x
      invFun a := a ^ (1 / x)
      map_rel_iff' {a b} := by simpa using ENNReal.rpow_le_rpow_iff hx
      left_inv a := by simpa using Or.inl hx.ne'
      right_inv a := by simpa using Or.inl hx.ne'
    }
  g.map_iSup _
end ENNReal


