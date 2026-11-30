-- Prove2me | Definitions.hex_6a.hex_29.Def_dusart_mesh_upper_group303
-- name    : dusart_mesh_upper_group303
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:19:21.325041+00:00
-- url     : https://prove2.me/theorems/6a29ca1e-d53f-4997-99d9-af2e0c453f22
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_54.hex_38.Def_dusart_mesh_upper_group303_part00
import Definitions.hex_bb.hex_d6.Def_dusart_mesh_upper_group303_part01
import Definitions.hex_d9.hex_75.Def_dusart_mesh_upper_group303_part02
import Definitions.hex_f6.hex_0a.Def_dusart_mesh_upper_group303_part03
import Definitions.hex_71.hex_ab.Def_dusart_mesh_upper_group303_part04
import Definitions.hex_4a.hex_62.Def_dusart_mesh_upper_group303_part05
import Definitions.hex_be.hex_e4.Def_dusart_mesh_upper_group303_part06
import Definitions.hex_be.hex_b1.Def_dusart_mesh_upper_group303_part07
import Definitions.hex_64.hex_09.Def_dusart_mesh_upper_group303_part08
import Definitions.hex_46.hex_76.Def_dusart_mesh_upper_group303_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g303 : DusartNumeric.GenericSpec 3472220416 3488997632 3472150344590869 3488937357952496 := by
 intro S step compose
 exact (compose (g303_part0 S step @compose) (compose (g303_part1 S step @compose) (compose (g303_part2 S step @compose) (compose (g303_part3 S step @compose) (compose (g303_part4 S step @compose) (compose (g303_part5 S step @compose) (compose (g303_part6 S step @compose) (compose (g303_part7 S step @compose) (compose (g303_part8 S step @compose) (g303_part9 S step @compose))))))))))
end DusartFinitePlain


