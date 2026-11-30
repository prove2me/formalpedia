-- Prove2me | Definitions.hex_a8.hex_48.Def_dusart_mesh_upper_group609
-- name    : dusart_mesh_upper_group609
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:06:17.048159+00:00
-- url     : https://prove2.me/theorems/a8488af3-3ede-4072-acb6-a07bdd2be670
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_92.hex_ef.Def_dusart_mesh_upper_group609_part00
import Definitions.hex_30.hex_41.Def_dusart_mesh_upper_group609_part01
import Definitions.hex_a4.hex_86.Def_dusart_mesh_upper_group609_part02
import Definitions.hex_b3.hex_14.Def_dusart_mesh_upper_group609_part03
import Definitions.hex_1a.hex_59.Def_dusart_mesh_upper_group609_part04
import Definitions.hex_8f.hex_4a.Def_dusart_mesh_upper_group609_part05
import Definitions.hex_a0.hex_27.Def_dusart_mesh_upper_group609_part06
import Definitions.hex_6b.hex_0b.Def_dusart_mesh_upper_group609_part07
import Definitions.hex_c8.hex_b8.Def_dusart_mesh_upper_group609_part08
import Definitions.hex_d8.hex_60.Def_dusart_mesh_upper_group609_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g609 : DusartNumeric.GenericSpec 8606048512 8622825728 8605992364489636 8622762531344729 := by
 intro S step compose
 exact (compose (g609_part0 S step @compose) (compose (g609_part1 S step @compose) (compose (g609_part2 S step @compose) (compose (g609_part3 S step @compose) (compose (g609_part4 S step @compose) (compose (g609_part5 S step @compose) (compose (g609_part6 S step @compose) (compose (g609_part7 S step @compose) (compose (g609_part8 S step @compose) (g609_part9 S step @compose))))))))))
end DusartFinitePlain


