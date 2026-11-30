-- Prove2me | Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
-- name    : Lc_LiCriterion_LogDerivPole
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:56:55.790612+00:00
-- url     : https://prove2.me/theorems/db9e4a7f-ae45-4301-b1e1-f59141281292
-- title:
--   Log Deriv Pole
-- statement:
--   Definitions and structural lemmas for Log Deriv Pole, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
set_option autoImplicit false
open scoped Topology
open Filter
namespace LiCriterion
end LiCriterion


