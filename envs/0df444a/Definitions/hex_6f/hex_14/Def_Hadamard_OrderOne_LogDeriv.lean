-- Prove2me | Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
-- name    : Hadamard_OrderOne_LogDeriv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:26:56.48964+00:00
-- url     : https://prove2.me/theorems/6f142fba-6c93-4c2a-b77f-00773c754159
-- title:
--   Log Deriv
-- statement:
--   Definitions and structural lemmas for Log Deriv, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDeriv.lean

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
namespace Hadamard
namespace OrderOne
end OrderOne
end Hadamard


