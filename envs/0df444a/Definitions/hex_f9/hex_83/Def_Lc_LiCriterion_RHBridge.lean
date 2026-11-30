-- Prove2me | Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
-- name    : Lc_LiCriterion_RHBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:06:46.054565+00:00
-- url     : https://prove2.me/theorems/f983e41d-a963-413e-80db-a652d93a3977
-- title:
--   RHBridge
-- statement:
--   Definitions and structural lemmas for RHBridge, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/RHBridge.lean

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
set_option autoImplicit false
open Complex
open scoped Topology
namespace LiCriterion
end LiCriterion


