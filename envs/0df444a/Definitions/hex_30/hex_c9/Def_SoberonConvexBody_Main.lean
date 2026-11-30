-- Prove2me | Definitions.hex_30.hex_c9.Def_SoberonConvexBody_Main
-- name    : SoberonConvexBody_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:13:00.038029+00:00
-- url     : https://prove2.me/theorems/30c9741b-7c93-551c-bc97-3d927d3f3ac7
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Main.lean

import Mathlib
import Definitions.hex_5d.hex_21.Def_SoberonConvexBody_SupportExpansion
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
def EquipartitionWalsh (μ : Measure E4) (c : HyperplaneCfg) : Prop :=
  ∀ I : Walsh4.Index, I.Nonempty → walsh μ c I = 0
def NoEquipartition (K : Set E4) : Prop :=
  ∀ c, UnitCfg c → ¬ Cells.EqualCellMasses (volume.restrict K) c
end SoberonConvexBody


