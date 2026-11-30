-- Prove2me | Definitions.hex_3d.hex_fd.Def_SourceProof_873490554cbf425fc0b0c4cb
-- name    : SourceProof_873490554cbf425fc0b0c4cb
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:36:58.121344+00:00
-- url     : https://prove2.me/theorems/3dfd6948-86c8-494a-a4dd-fc11c4022ce6
-- title:
--   Source proof: index Comap
-- statement:
--   This module preserves the source proof of index Comap in the Martingale development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Martingale.lean#L63-L67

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

namespace Submartingale

theorem _root_.Prove2MeSourceProof.h_873490554cbf425fc0b0c4cb [LE E] (hX : Submartingale X 𝓕 P) (hf : Monotone f) :
    Submartingale (X ∘ f) (𝓕.indexComap hf) P :=
  ⟨(_root_.Prove2MeSourceProof.h_60ea8ab7fa051a5f3eb8a4eb (hX := hX.stronglyAdapted)) hf, fun _ _ hij ↦ hX.ae_le_condExp (hf hij),
    fun _ ↦ hX.integrable _⟩
end Submartingale

end IndexComap

section ConvexComp

variable [CompleteSpace E] [SigmaFiniteFiltration P 𝓕] {φ : E → ℝ}

end ConvexComp

end MeasureTheory


