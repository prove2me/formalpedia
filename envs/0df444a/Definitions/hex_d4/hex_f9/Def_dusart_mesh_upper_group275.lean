-- Prove2me | Definitions.hex_d4.hex_f9.Def_dusart_mesh_upper_group275
-- name    : dusart_mesh_upper_group275
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:12:08.972125+00:00
-- url     : https://prove2.me/theorems/d4f92490-2bff-48af-bbd7-d7b506808a10
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_5b.hex_65.Def_dusart_mesh_upper_group275_part00
import Definitions.hex_31.hex_b4.Def_dusart_mesh_upper_group275_part01
import Definitions.hex_a4.hex_93.Def_dusart_mesh_upper_group275_part02
import Definitions.hex_37.hex_5f.Def_dusart_mesh_upper_group275_part03
import Definitions.hex_ae.hex_50.Def_dusart_mesh_upper_group275_part04
import Definitions.hex_ec.hex_1f.Def_dusart_mesh_upper_group275_part05
import Definitions.hex_dc.hex_39.Def_dusart_mesh_upper_group275_part06
import Definitions.hex_e2.hex_85.Def_dusart_mesh_upper_group275_part07
import Definitions.hex_45.hex_5b.Def_dusart_mesh_upper_group275_part08
import Definitions.hex_e7.hex_bc.Def_dusart_mesh_upper_group275_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g275 : DusartNumeric.GenericSpec 3002458368 3019235584 3002401907454734 3019174174906521 := by
 intro S step compose
 exact (compose (g275_part0 S step @compose) (compose (g275_part1 S step @compose) (compose (g275_part2 S step @compose) (compose (g275_part3 S step @compose) (compose (g275_part4 S step @compose) (compose (g275_part5 S step @compose) (compose (g275_part6 S step @compose) (compose (g275_part7 S step @compose) (compose (g275_part8 S step @compose) (g275_part9 S step @compose))))))))))
end DusartFinitePlain


