-- Prove2me | Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
-- name    : SoberonConvexBody_Cells
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:54:13.783004+00:00
-- url     : https://prove2.me/theorems/58ae6a18-0292-58bb-b376-26559bbe26c8
-- title:
--   Cells
-- statement:
--   Definitions and structural lemmas for Cells, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
namespace Cells
open Set MeasureTheory
open scoped BigOperators
abbrev E4 := EuclideanSpace ℝ (Fin 4)
structure HyperplaneCfg where
  normal : Fin 4 → E4
  offset : Fin 4 → ℝ
def pattern (c : HyperplaneCfg) (x : E4) : Walsh4.Pattern :=
  fun i => decide (¬ inner ℝ x (c.normal i) < c.offset i)
def cell (c : HyperplaneCfg) (s : Walsh4.Pattern) : Set E4 :=
  {x | pattern c x = s}
def cellMass (μ : Measure E4) (c : HyperplaneCfg) (s : Walsh4.Pattern) : ℝ :=
  μ.real (cell c s)
def EqualCellMasses (μ : Measure E4) (c : HyperplaneCfg) : Prop :=
  ∀ s : Walsh4.Pattern, cellMass μ c s = μ.real Set.univ / 16
def signCharacter (c : HyperplaneCfg) (I : Walsh4.Index) (x : E4) : ℝ :=
  Walsh4.char I (pattern c x)
def cellWalsh (μ : Measure E4) (c : HyperplaneCfg) (I : Walsh4.Index) : ℝ :=
  Walsh4.transform (cellMass μ c) I
end Cells
end SoberonConvexBody


