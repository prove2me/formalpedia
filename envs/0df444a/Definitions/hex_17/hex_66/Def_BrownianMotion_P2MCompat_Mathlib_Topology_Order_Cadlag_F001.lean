-- Prove2me | Definitions.hex_17.hex_66.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F001
-- name    : BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:10:56.241811+00:00
-- url     : https://prove2.me/theorems/176623b3-562e-413b-97e4-7662bef99e82
-- title:
--   BrownianMotion definitions: Cadlag
-- statement:
--   This module preserves the definitions and supporting declarations in the Cadlag development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Order/Cadlag.lean#L175-L194

import Definitions.hex_3c.hex_c8.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Nick Kuhn, Yongxi Lin, Rohit Manokaran, Etienne Marion, Kexing Ying
-/

/-! # Càdlàg functions

This file defines *càdlàg functions*, i.e. right-continuous functions with left limits. These
are for instance a common hypothesis made on stochastic processes.

Using the `to_dual` machinery we also define *càglàd functions* (left-continuous with right limits).

-/

@[expose] public section

open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

to_dual_name_hint Right Left, Cadlag Caglad

variable {X Y : Type*} [TopologicalSpace X] {f g : X → Y}

section Basic

variable [Preorder X] [TopologicalSpace Y]

/- TODO: Cannot tag this with `fun_prop` because it fails when tagging a lemma
because of `to_dual`. -/

end Basic

section LinearOrder

variable [LinearOrder X] [TopologicalSpace Y]

-- TODO: tag `leftLim` with `to_dual` to use `to_dual` here.

end LinearOrder

section PseudoMetricSpace

variable [LinearOrder X] [PseudoMetricSpace Y]

/-- A càdlàg function is locally bounded. -/
@[to_dual /-- A càglàd function is locally bounded. -/]
lemma IsCadlag.isLocallyBounded (hf : IsCadlag f) (x : X) : ∃ t ∈ 𝓝 x, IsBounded (f '' t) := by
  obtain ⟨l, hl⟩ := hf.2 x
  obtain ⟨-, ⟨⟨A, ⟨hA, ⟨W, hW, rfl⟩⟩⟩, hAW⟩⟩ := Metric.exists_isBounded_image_of_tendsto hl
  obtain ⟨-, ⟨⟨B, ⟨hB, ⟨R, hR, rfl⟩⟩⟩, hBR⟩⟩ :=
    Metric.exists_isBounded_image_of_tendsto (hf.1 x).tendsto
  refine ⟨A ∩ B, inter_mem hA hB, ?_⟩
  apply ((hAW.union hBR).union (isBounded_singleton (x := f x))).subset
  rintro _ ⟨y, ⟨hyL, hyR⟩ , rfl⟩
  rcases lt_trichotomy y x with (hlt | heq | hgt)
  · grind [hW hlt]
  · grind
  · grind [hR hgt]
/-- A càdlàg function maps compact sets to bounded sets. -/
@[to_dual /-- A càglàd function maps compact sets to bounded sets. -/]
lemma isBounded_image_of_isCadlag_of_isCompact (hf : IsCadlag f) {s : Set X} (hs : IsCompact s) :
    IsBounded (f '' s) :=
  isBounded_image_of_isLocallyBounded_of_isCompact hs hf.isLocallyBounded
end PseudoMetricSpace


