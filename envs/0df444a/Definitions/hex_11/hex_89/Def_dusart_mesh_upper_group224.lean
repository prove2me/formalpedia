-- Prove2me | Definitions.hex_11.hex_89.Def_dusart_mesh_upper_group224
-- name    : dusart_mesh_upper_group224
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:04:10.430987+00:00
-- url     : https://prove2.me/theorems/1189afef-806b-4d15-bfe7-11e98b598e92
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_95.hex_10.Def_dusart_mesh_upper_group224_part00
import Definitions.hex_10.hex_3e.Def_dusart_mesh_upper_group224_part01
import Definitions.hex_12.hex_ad.Def_dusart_mesh_upper_group224_part02
import Definitions.hex_b3.hex_78.Def_dusart_mesh_upper_group224_part03
import Definitions.hex_dc.hex_7a.Def_dusart_mesh_upper_group224_part04
import Definitions.hex_9a.hex_92.Def_dusart_mesh_upper_group224_part05
import Definitions.hex_ee.hex_66.Def_dusart_mesh_upper_group224_part06
import Definitions.hex_db.hex_de.Def_dusart_mesh_upper_group224_part07
import Definitions.hex_cf.hex_8b.Def_dusart_mesh_upper_group224_part08
import Definitions.hex_5e.hex_e3.Def_dusart_mesh_upper_group224_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g224 : DusartNumeric.GenericSpec 2146820352 2163597568 2146773614171403 2163552977765076 := by
 intro S step compose
 exact (compose (g224_part0 S step @compose) (compose (g224_part1 S step @compose) (compose (g224_part2 S step @compose) (compose (g224_part3 S step @compose) (compose (g224_part4 S step @compose) (compose (g224_part5 S step @compose) (compose (g224_part6 S step @compose) (compose (g224_part7 S step @compose) (compose (g224_part8 S step @compose) (g224_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g224


