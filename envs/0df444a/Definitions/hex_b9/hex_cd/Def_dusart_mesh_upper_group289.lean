-- Prove2me | Definitions.hex_b9.hex_cd.Def_dusart_mesh_upper_group289
-- name    : dusart_mesh_upper_group289
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:17:16.111613+00:00
-- url     : https://prove2.me/theorems/b9cdf7b7-ffb9-498e-9b16-8f8a276472ad
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_9d.hex_05.Def_dusart_mesh_upper_group289_part00
import Definitions.hex_84.hex_45.Def_dusart_mesh_upper_group289_part01
import Definitions.hex_db.hex_db.Def_dusart_mesh_upper_group289_part02
import Definitions.hex_94.hex_7f.Def_dusart_mesh_upper_group289_part03
import Definitions.hex_33.hex_d0.Def_dusart_mesh_upper_group289_part04
import Definitions.hex_ab.hex_48.Def_dusart_mesh_upper_group289_part05
import Definitions.hex_d8.hex_0f.Def_dusart_mesh_upper_group289_part06
import Definitions.hex_fe.hex_65.Def_dusart_mesh_upper_group289_part07
import Definitions.hex_18.hex_d0.Def_dusart_mesh_upper_group289_part08
import Definitions.hex_41.hex_b1.Def_dusart_mesh_upper_group289_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g289 : DusartNumeric.GenericSpec 3237339392 3254116608 3237278869397154 3254055688436412 := by
 intro S step compose
 exact (compose (g289_part0 S step @compose) (compose (g289_part1 S step @compose) (compose (g289_part2 S step @compose) (compose (g289_part3 S step @compose) (compose (g289_part4 S step @compose) (compose (g289_part5 S step @compose) (compose (g289_part6 S step @compose) (compose (g289_part7 S step @compose) (compose (g289_part8 S step @compose) (g289_part9 S step @compose))))))))))
end DusartFinitePlain


