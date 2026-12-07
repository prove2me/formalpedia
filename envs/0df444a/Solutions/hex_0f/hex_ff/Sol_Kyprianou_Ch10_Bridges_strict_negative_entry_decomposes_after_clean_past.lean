-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.strict_negative_entry_decomposes_after_clean_past
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:11:26.464479+00:00
-- url     : https://prove2.me/submissions/011cf0c6-8e09-4eb5-9a1a-05fa980b2b3b

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Data.ENNReal.Operations

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω : Type*} (X : Time → Ω → ℝ) (w : Ω) (t : Time)
    (hPre : ∀ s : Time, s < t → 0 ≤ X s w) :
    Levy.firstStrictNegative X w =
      (t : Mass) + Levy.firstStrictNegative (fun s => X (t+s)) w := by
  let S := {v : Mass | v ≠ ⊤ ∧ X v.toNNReal w < 0}
  let R := {v : Mass | v ≠ ⊤ ∧ X (t+v.toNNReal) w < 0}
  change sInf S = (t : Mass) + sInf R
  rw [ENNReal.add_sInf]
  apply le_antisymm
  · refine le_iInf₂ ?_
    intro v hv
    have hfin : (t : Mass) + v ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,hv.1⟩
    apply sInf_le
    refine ⟨hfin,?_⟩
    have h := ENNReal.toNNReal_add (r₁ := (t : Mass)) ENNReal.coe_ne_top hv.1
    simpa only [h,ENNReal.toNNReal_coe] using hv.2
  · apply le_sInf
    intro v hv
    have ht : t ≤ v.toNNReal := by
      by_contra! H
      exact (not_lt_of_ge (hPre _ H)) hv.2
    let z : Time := v.toNNReal - t
    have hsum : t + z = v.toNNReal := add_tsub_cancel_of_le ht
    have hz : (z : Mass) ∈ R := by
      refine ⟨ENNReal.coe_ne_top,?_⟩
      simpa only [ENNReal.toNNReal_coe,hsum] using hv.2
    have h : (⨅ b ∈ R, (t : Mass) + b) ≤ (t : Mass) + (z : Mass) := iInf₂_le (z : Mass) hz
    rwa [← ENNReal.coe_add,hsum,ENNReal.coe_toNNReal hv.1] at h
