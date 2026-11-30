-- Prove2me | Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
-- name    : Hadamard_OrderOne_OrderFromMaxModulus
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:20:24.228685+00:00
-- url     : https://prove2.me/theorems/8c3b3b19-8e59-51b7-9ff4-9620090d7b12
-- title:
--   Order From Max Modulus
-- statement:
--   Definitions and structural lemmas for Order From Max Modulus, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/OrderFromMaxModulus.lean

import Mathlib.Order.LiminfLimsup
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
set_option autoImplicit false
namespace Hadamard
open Complex Real Filter
end Hadamard


