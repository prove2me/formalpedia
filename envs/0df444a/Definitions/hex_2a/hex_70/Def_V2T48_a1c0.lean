-- Prove2me | Definitions.hex_2a.hex_70.Def_V2T48_a1c0
-- name    : V2T48_a1c0
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T06:37:04.535392+00:00
-- url     : https://prove2.me/theorems/2a70d72b-a208-55e3-9a52-28ac38ec4e8d
-- title:
--   V2T48_a1c0
-- statement:
--   Kernel-checked sieve chunk 0 of `θ` on `[1000000,1153229)`: one step of the bit-mask prime sieve, verified by `decide +kernel` on `resEqT`.

import Mathlib
import Definitions.hex_e0.hex_71.Def_V2T47_PsiSieve

namespace TernaryGoldbach.Prelim.SieveTab

set_option maxRecDepth 100000 in
def gs0 : List (ℕ × ℕ × ℕ) := [(3471, 13818975545, 13818975550), (3725, 0, 0), (3713, 0, 0), (3824, 0, 0), (3867, 0, 0), (3744, 0, 0), (3993, 0, 0), (4023, 0, 0), (4024, 0, 0), (3970, 0, 0), (3943, 0, 0), (3888, 0, 0), (3876, 0, 0), (3918, 0, 0), (3642, 0, 0), (3601, 0, 0), (3546, 0, 0), (3546, 0, 0), (3506, 0, 0), (3646, 0, 0), (3618, 0, 0), (3537, 0, 0), (3787, 0, 0), (3691, 0, 0), (3456, 0, 0), (3692, 0, 0), (3846, 0, 0), (3695, 0, 0), (3848, 0, 0), (4017, 0, 0), (4199, 0, 0), (4089, 0, 0), (4146, 0, 0), (3910, 0, 0), (4050, 0, 0), (4107, 0, 0), (4150, 0, 0), (4109, 0, 0), (4012, 0, 0), (3804, 0, 0)]

set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
theorem chunk0 : resEqT (outerT 5 1 3 1 1000000 998471582592719 998496396556575 13815509781 13815511333 gs0)
    1153229 1151804403192642 1151871408953516 13957827842 13958325537 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab


