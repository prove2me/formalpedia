-- Prove2me | Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
-- name    : Hadamard_OrderOne_ZeroCountingBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:32:48.195378+00:00
-- url     : https://prove2.me/theorems/b39b8fbc-da0a-466c-a723-ec4d90832bdd
-- title:
--   Zero Counting Bounds
-- statement:
--   Definitions and structural lemmas for Zero Counting Bounds, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/ZeroCountingBounds.lean

import Mathlib.Data.Set.Card
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
import Definitions.hex_9f.hex_16.Def_Hadamard_ZeroSet
set_option autoImplicit false
open scoped BigOperators
namespace Hadamard
open Complex Real Filter Metric MeromorphicOn
namespace OrderOne
end OrderOne
end Hadamard


