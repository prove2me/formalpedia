-- Prove2me | Definitions.hex_a5.hex_98.Def_dusart_mesh_upper_group218
-- name    : dusart_mesh_upper_group218
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:03:02.693142+00:00
-- url     : https://prove2.me/theorems/a598b31e-4dc7-4d86-9285-1ee8cc96f5ce
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_5e.hex_d8.Def_dusart_mesh_upper_group218_part00
import Definitions.hex_9b.hex_2c.Def_dusart_mesh_upper_group218_part01
import Definitions.hex_b2.hex_89.Def_dusart_mesh_upper_group218_part02
import Definitions.hex_f1.hex_a8.Def_dusart_mesh_upper_group218_part03
import Definitions.hex_79.hex_aa.Def_dusart_mesh_upper_group218_part04
import Definitions.hex_a3.hex_ee.Def_dusart_mesh_upper_group218_part05
import Definitions.hex_db.hex_ae.Def_dusart_mesh_upper_group218_part06
import Definitions.hex_53.hex_e3.Def_dusart_mesh_upper_group218_part07
import Definitions.hex_f7.hex_58.Def_dusart_mesh_upper_group218_part08
import Definitions.hex_63.hex_bc.Def_dusart_mesh_upper_group218_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g218 : DusartNumeric.GenericSpec 2046157056 2062934272 2046118247616594 2062887667533560 := by
 intro S step compose
 exact (compose (g218_part0 S step @compose) (compose (g218_part1 S step @compose) (compose (g218_part2 S step @compose) (compose (g218_part3 S step @compose) (compose (g218_part4 S step @compose) (compose (g218_part5 S step @compose) (compose (g218_part6 S step @compose) (compose (g218_part7 S step @compose) (compose (g218_part8 S step @compose) (g218_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g218


