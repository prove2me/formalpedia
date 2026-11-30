-- Prove2me | Definitions.hex_62.hex_c2.Def_dusart_mesh_upper_group392
-- name    : dusart_mesh_upper_group392
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:38:26.72405+00:00
-- url     : https://prove2.me/theorems/62c24989-2f37-48f8-9d1b-d7cba25137a1
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_8e.hex_b9.Def_dusart_mesh_upper_group392_part00
import Definitions.hex_20.hex_92.Def_dusart_mesh_upper_group392_part01
import Definitions.hex_1e.hex_80.Def_dusart_mesh_upper_group392_part02
import Definitions.hex_cf.hex_72.Def_dusart_mesh_upper_group392_part03
import Definitions.hex_99.hex_0c.Def_dusart_mesh_upper_group392_part04
import Definitions.hex_f0.hex_1a.Def_dusart_mesh_upper_group392_part05
import Definitions.hex_73.hex_83.Def_dusart_mesh_upper_group392_part06
import Definitions.hex_2e.hex_4f.Def_dusart_mesh_upper_group392_part07
import Definitions.hex_85.hex_45.Def_dusart_mesh_upper_group392_part08
import Definitions.hex_41.hex_59.Def_dusart_mesh_upper_group392_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g392 : DusartNumeric.GenericSpec 4965392640 4982169856 4965331966797897 4982100447190138 := by
 intro S step compose
 exact (compose (g392_part0 S step @compose) (compose (g392_part1 S step @compose) (compose (g392_part2 S step @compose) (compose (g392_part3 S step @compose) (compose (g392_part4 S step @compose) (compose (g392_part5 S step @compose) (compose (g392_part6 S step @compose) (compose (g392_part7 S step @compose) (compose (g392_part8 S step @compose) (g392_part9 S step @compose))))))))))
end DusartFinitePlain


