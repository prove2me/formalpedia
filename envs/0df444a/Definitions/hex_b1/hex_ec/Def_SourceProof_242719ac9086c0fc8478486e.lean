-- Prove2me | Definitions.hex_b1.hex_ec.Def_SourceProof_242719ac9086c0fc8478486e
-- name    : SourceProof_242719ac9086c0fc8478486e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:43:46.221493+00:00
-- url     : https://prove2.me/theorems/b1ecd201-9d81-4222-859a-1033084d6cad
-- title:
--   Source proof: submartingale norm
-- statement:
--   This module preserves the source proof of submartingale norm in the Martingale development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Martingale.lean#L86-L89

import Definitions.hex_3c.hex_a0.Def_SourceProof_fc2c0b15cdfac23868d8a998

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

/-!
# Properties of martingales and submartingales

This file contains auxiliary results about martingales and submartingales that are not yet in
Mathlib.

## Main statements

* `Martingale.indicator`: the product of a martingale with the indicator of a set that is
  measurable with respect to the first σ-algebra of the filtration is a martingale.
* `Martingale.indexComap`, `Submartingale.indexComap`: reindexing a (sub)martingale along a monotone
  map gives a (sub)martingale with respect to the filtration `Filtration.indexComap`.
* `Martingale.submartingale_convex_comp`: the composition of a martingale with a continuous convex
  function is a submartingale.
* `Martingale.submartingale_norm`: the norm of a martingale is a submartingale.
* `Submartingale.monotone_convex_comp`: the composition of a submartingale with a monotone
  continuous convex function is a submartingale.
-/

@[expose] public section

namespace MeasureTheory

variable {ι Ω E : Type*} [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}

section Basic

end Basic

section IndexComap

variable {ι' : Type*} [Preorder ι'] {f : ι' → ι}

end IndexComap

section ConvexComp

variable [CompleteSpace E] [SigmaFiniteFiltration P 𝓕] {φ : E → ℝ}

namespace Martingale

theorem _root_.Prove2MeSourceProof.h_242719ac9086c0fc8478486e (hX : Martingale X 𝓕 P) :
    Submartingale (fun t ω ↦ ‖X t ω‖) 𝓕 P :=
  (_root_.Prove2MeSourceProof.h_fc2c0b15cdfac23868d8a998 (hX := hX)) convexOn_univ_norm continuous_norm fun i ↦ (hX.integrable i).norm
end Martingale

end ConvexComp

end MeasureTheory


