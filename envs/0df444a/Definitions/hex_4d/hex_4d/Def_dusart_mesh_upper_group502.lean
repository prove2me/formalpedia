-- Prove2me | Definitions.hex_4d.hex_4d.Def_dusart_mesh_upper_group502
-- name    : dusart_mesh_upper_group502
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:52:07.284983+00:00
-- url     : https://prove2.me/theorems/4d4d46a7-b1fb-4632-8641-fb1f9e458660
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_4f.hex_3a.Def_dusart_mesh_upper_group502_part00
import Definitions.hex_b2.hex_7e.Def_dusart_mesh_upper_group502_part01
import Definitions.hex_78.hex_7a.Def_dusart_mesh_upper_group502_part02
import Definitions.hex_de.hex_6e.Def_dusart_mesh_upper_group502_part03
import Definitions.hex_3d.hex_7c.Def_dusart_mesh_upper_group502_part04
import Definitions.hex_dd.hex_12.Def_dusart_mesh_upper_group502_part05
import Definitions.hex_d9.hex_e3.Def_dusart_mesh_upper_group502_part06
import Definitions.hex_f4.hex_92.Def_dusart_mesh_upper_group502_part07
import Definitions.hex_d3.hex_72.Def_dusart_mesh_upper_group502_part08
import Definitions.hex_44.hex_a2.Def_dusart_mesh_upper_group502_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g502 : DusartNumeric.GenericSpec 6810886400 6827663616 6810831926992327 6827612744967930 := by
 intro S step compose
 exact (compose (g502_part0 S step @compose) (compose (g502_part1 S step @compose) (compose (g502_part2 S step @compose) (compose (g502_part3 S step @compose) (compose (g502_part4 S step @compose) (compose (g502_part5 S step @compose) (compose (g502_part6 S step @compose) (compose (g502_part7 S step @compose) (compose (g502_part8 S step @compose) (g502_part9 S step @compose))))))))))
end DusartFinitePlain


