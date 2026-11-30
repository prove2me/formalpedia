-- Prove2me | Definitions.hex_6f.hex_b1.Def_dusart_mesh_upper_group496
-- name    : dusart_mesh_upper_group496
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:51:52.833459+00:00
-- url     : https://prove2.me/theorems/6fb1fa78-9584-43cd-8525-ab83f96a0e69
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ee.hex_a8.Def_dusart_mesh_upper_group496_part00
import Definitions.hex_0c.hex_15.Def_dusart_mesh_upper_group496_part01
import Definitions.hex_0e.hex_d4.Def_dusart_mesh_upper_group496_part02
import Definitions.hex_5c.hex_bb.Def_dusart_mesh_upper_group496_part03
import Definitions.hex_81.hex_ee.Def_dusart_mesh_upper_group496_part04
import Definitions.hex_8a.hex_3f.Def_dusart_mesh_upper_group496_part05
import Definitions.hex_3e.hex_76.Def_dusart_mesh_upper_group496_part06
import Definitions.hex_90.hex_80.Def_dusart_mesh_upper_group496_part07
import Definitions.hex_e0.hex_57.Def_dusart_mesh_upper_group496_part08
import Definitions.hex_4d.hex_ac.Def_dusart_mesh_upper_group496_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g496 : DusartNumeric.GenericSpec 6710223104 6727000320 6710173993638566 6726937500585803 := by
 intro S step compose
 exact (compose (g496_part0 S step @compose) (compose (g496_part1 S step @compose) (compose (g496_part2 S step @compose) (compose (g496_part3 S step @compose) (compose (g496_part4 S step @compose) (compose (g496_part5 S step @compose) (compose (g496_part6 S step @compose) (compose (g496_part7 S step @compose) (compose (g496_part8 S step @compose) (g496_part9 S step @compose))))))))))
end DusartFinitePlain


