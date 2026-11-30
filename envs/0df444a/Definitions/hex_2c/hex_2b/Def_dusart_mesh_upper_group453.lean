-- Prove2me | Definitions.hex_2c.hex_2b.Def_dusart_mesh_upper_group453
-- name    : dusart_mesh_upper_group453
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:46:22.952325+00:00
-- url     : https://prove2.me/theorems/2c2b3393-79e6-45d9-bc27-1dde038740f3
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_02.hex_b5.Def_dusart_mesh_upper_group453_part00
import Definitions.hex_4d.hex_d5.Def_dusart_mesh_upper_group453_part01
import Definitions.hex_fa.hex_78.Def_dusart_mesh_upper_group453_part02
import Definitions.hex_43.hex_5f.Def_dusart_mesh_upper_group453_part03
import Definitions.hex_92.hex_24.Def_dusart_mesh_upper_group453_part04
import Definitions.hex_a7.hex_85.Def_dusart_mesh_upper_group453_part05
import Definitions.hex_e7.hex_17.Def_dusart_mesh_upper_group453_part06
import Definitions.hex_b1.hex_d5.Def_dusart_mesh_upper_group453_part07
import Definitions.hex_5e.hex_43.Def_dusart_mesh_upper_group453_part08
import Definitions.hex_1e.hex_60.Def_dusart_mesh_upper_group453_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g453 : DusartNumeric.GenericSpec 5988802816 6005580032 5988744626008700 6005513544703345 := by
 intro S step compose
 exact (compose (g453_part0 S step @compose) (compose (g453_part1 S step @compose) (compose (g453_part2 S step @compose) (compose (g453_part3 S step @compose) (compose (g453_part4 S step @compose) (compose (g453_part5 S step @compose) (compose (g453_part6 S step @compose) (compose (g453_part7 S step @compose) (compose (g453_part8 S step @compose) (g453_part9 S step @compose))))))))))
end DusartFinitePlain


