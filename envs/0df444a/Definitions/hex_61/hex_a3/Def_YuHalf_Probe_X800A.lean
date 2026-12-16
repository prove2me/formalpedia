-- Prove2me | Definitions.hex_61.hex_a3.Def_YuHalf_Probe_X800A
-- name    : YuHalf_Probe_X800A
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-16T03:57:25.190455+00:00
-- url     : https://prove2.me/theorems/61a34265-f6e6-596f-898f-a2c9cc8b4c34

import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
set_option autoImplicit false

namespace YuQ9.Cert.FourierEval

open YuHalf.Cert

/-- doc -/
abbrev QPair := Int × Nat

def qZero : QPair := (0, 1)

def intLe (a b : Int) : Bool := decide (a ≤ b)

def qMul (a b : QPair) : QPair := (a.1 * b.1, a.2 * b.2)

end YuQ9.Cert.FourierEval

def probeFinal : Nat := 1


