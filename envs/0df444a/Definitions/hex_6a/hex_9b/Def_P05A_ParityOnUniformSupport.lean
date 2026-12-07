-- Prove2me | Definitions.hex_6a.hex_9b.Def_P05A_ParityOnUniformSupport
-- name    : P05A_ParityOnUniformSupport
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T17:07:57.646242+00:00
-- url     : https://prove2.me/theorems/6a9ba258-8fc7-5155-8f62-63b2ad50c23b
-- title:
--   Parity extension for uniform Boolean marginals
-- statement:
--   Extends the finite Boolean marginal definitions with bit values, parity, a coordinate flip and the all-false input.
-- source:
--   Scoped equality-case result from the P05-A finite uniform-marginals analysis.

import Definitions.hex_f4.hex_8d.Def_P05UniformSupport
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace P05UniformSupport

def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

def parity {k : ℕ} (x : BitString k) : ZMod 2 :=
  ∑ i : Fin k, bitValue (x i)

def flipAt {k : ℕ} (x : BitString k) (i : Fin k) : BitString k :=
  Function.update x i (!x i)

def allFalse (k : ℕ) : BitString k := fun _ => false

end P05UniformSupport


