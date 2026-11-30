-- Prove2me | Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
-- name    : Lc_LiCriterion_ReverseDirection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:07:59.090349+00:00
-- url     : https://prove2.me/theorems/6a29b9ab-ae5c-5640-ab5e-a0c4e63bb12f
-- title:
--   Reverse Direction
-- statement:
--   Definitions and structural lemmas for Reverse Direction, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/ReverseDirection.lean

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
namespace LiCriterion
noncomputable section
abbrev φ : ℂ → ℂ := phi riemannXi
abbrev g : ℂ → ℂ := LiCriterion.logDeriv (φ := φ)
noncomputable def zseq (z0 : ℂ) (n : ℕ) : ℂ :=
  (((1 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * z0
end
end LiCriterion


