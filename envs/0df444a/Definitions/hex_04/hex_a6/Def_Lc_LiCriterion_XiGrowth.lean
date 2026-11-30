-- Prove2me | Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
-- name    : Lc_LiCriterion_XiGrowth
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:07:19.068339+00:00
-- url     : https://prove2.me/theorems/04a6f040-49d5-44ee-8bfb-d2d17dae3dc8
-- title:
--   Xi Growth
-- statement:
--   Definitions and structural lemmas for Xi Growth, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
set_option autoImplicit false
namespace LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
noncomputable abbrev PR : WeakFEPair ℂ := hurwitzEvenFEPair 0
noncomputable def bnd (C p r : ℝ) : ℝ :=
  C * rexp ((3/2 + r) * max (Real.log ((3/2 + r) / p)) 0)
  + C * rexp (r * max (Real.log (r / (p/2))) 0) * (2/p)
noncomputable def cst (p : ℝ) : ℝ := |Real.log p| + |Real.log (2/p)| + Real.log 3 + 1
end LiCriterion.XiGrowth


