-- Prove2me | Definitions.hex_7c.hex_e3.Def_SourceProof_7e06ceadaacd20b21e94a9c0
-- name    : SourceProof_7e06ceadaacd20b21e94a9c0
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:36:37.496345+00:00
-- url     : https://prove2.me/theorems/7ce37f9a-ea41-4ee4-bde6-9a55b241d13d
-- title:
--   Source proof: index Comap
-- statement:
--   This module preserves the source proof of index Comap in the Martingale development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Martingale.lean#L58-L61

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Definitions.hex_9a.hex_eb.Def_SourceProof_60ea8ab7fa051a5f3eb8a4eb
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic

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

namespace Martingale

theorem _root_.Prove2MeSourceProof.h_7e06ceadaacd20b21e94a9c0 (hX : Martingale X 𝓕 P) (hf : Monotone f) :
    Martingale (X ∘ f) (𝓕.indexComap hf) P :=
  ⟨(_root_.Prove2MeSourceProof.h_60ea8ab7fa051a5f3eb8a4eb (hX := hX.stronglyAdapted)) hf, fun _ _ hij ↦ hX.condExp_ae_eq (hf hij)⟩
end Martingale

end IndexComap

section ConvexComp

variable [CompleteSpace E] [SigmaFiniteFiltration P 𝓕] {φ : E → ℝ}

end ConvexComp

end MeasureTheory


