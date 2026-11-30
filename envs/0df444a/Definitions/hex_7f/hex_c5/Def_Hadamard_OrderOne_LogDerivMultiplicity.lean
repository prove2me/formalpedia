-- Prove2me | Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
-- name    : Hadamard_OrderOne_LogDerivMultiplicity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:33:44.80582+00:00
-- url     : https://prove2.me/theorems/7fc55188-9c9f-49aa-a19a-d27988d7e341
-- title:
--   Log Deriv Multiplicity
-- statement:
--   Definitions and structural lemmas for Log Deriv Multiplicity, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LogDerivMultiplicity.lean

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
namespace Hadamard
namespace OrderOne
abbrev WithMultiplicity (ι : Type) (m : ι → ℕ) : Type := Σ i : ι, Fin (m i)
end OrderOne
end Hadamard


