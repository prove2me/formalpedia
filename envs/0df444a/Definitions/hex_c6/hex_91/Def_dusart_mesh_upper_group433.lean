-- Prove2me | Definitions.hex_c6.hex_91.Def_dusart_mesh_upper_group433
-- name    : dusart_mesh_upper_group433
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:45:06.371993+00:00
-- url     : https://prove2.me/theorems/c6918f59-f445-452d-a9b8-6c4a24d48e00
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b4.hex_df.Def_dusart_mesh_upper_group433_part00
import Definitions.hex_be.hex_b9.Def_dusart_mesh_upper_group433_part01
import Definitions.hex_d2.hex_48.Def_dusart_mesh_upper_group433_part02
import Definitions.hex_c3.hex_4a.Def_dusart_mesh_upper_group433_part03
import Definitions.hex_62.hex_38.Def_dusart_mesh_upper_group433_part04
import Definitions.hex_ab.hex_7c.Def_dusart_mesh_upper_group433_part05
import Definitions.hex_3d.hex_9d.Def_dusart_mesh_upper_group433_part06
import Definitions.hex_79.hex_00.Def_dusart_mesh_upper_group433_part07
import Definitions.hex_ad.hex_66.Def_dusart_mesh_upper_group433_part08
import Definitions.hex_fa.hex_4c.Def_dusart_mesh_upper_group433_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g433 : DusartNumeric.GenericSpec 5653258496 5670035712 5653194244598227 5669980353835675 := by
 intro S step compose
 exact (compose (g433_part0 S step @compose) (compose (g433_part1 S step @compose) (compose (g433_part2 S step @compose) (compose (g433_part3 S step @compose) (compose (g433_part4 S step @compose) (compose (g433_part5 S step @compose) (compose (g433_part6 S step @compose) (compose (g433_part7 S step @compose) (compose (g433_part8 S step @compose) (g433_part9 S step @compose))))))))))
end DusartFinitePlain


