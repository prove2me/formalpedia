-- Prove2me | Definitions.hex_ba.hex_e0.Def_dusart_mesh_upper_group276
-- name    : dusart_mesh_upper_group276
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:12:08.75752+00:00
-- url     : https://prove2.me/theorems/bae0f1f4-d389-49f1-80de-9cbf5c437d93
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_9c.hex_02.Def_dusart_mesh_upper_group276_part00
import Definitions.hex_0d.hex_c4.Def_dusart_mesh_upper_group276_part01
import Definitions.hex_a9.hex_ab.Def_dusart_mesh_upper_group276_part02
import Definitions.hex_12.hex_f7.Def_dusart_mesh_upper_group276_part03
import Definitions.hex_87.hex_57.Def_dusart_mesh_upper_group276_part04
import Definitions.hex_71.hex_2e.Def_dusart_mesh_upper_group276_part05
import Definitions.hex_7e.hex_78.Def_dusart_mesh_upper_group276_part06
import Definitions.hex_23.hex_79.Def_dusart_mesh_upper_group276_part07
import Definitions.hex_18.hex_20.Def_dusart_mesh_upper_group276_part08
import Definitions.hex_c4.hex_7c.Def_dusart_mesh_upper_group276_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g276 : DusartNumeric.GenericSpec 3019235584 3036012800 3019174174906521 3035947132446844 := by
 intro S step compose
 exact (compose (g276_part0 S step @compose) (compose (g276_part1 S step @compose) (compose (g276_part2 S step @compose) (compose (g276_part3 S step @compose) (compose (g276_part4 S step @compose) (compose (g276_part5 S step @compose) (compose (g276_part6 S step @compose) (compose (g276_part7 S step @compose) (compose (g276_part8 S step @compose) (g276_part9 S step @compose))))))))))
end DusartFinitePlain


