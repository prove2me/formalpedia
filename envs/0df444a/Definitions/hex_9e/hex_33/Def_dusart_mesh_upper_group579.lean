-- Prove2me | Definitions.hex_9e.hex_33.Def_dusart_mesh_upper_group579
-- name    : dusart_mesh_upper_group579
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:01:38.051983+00:00
-- url     : https://prove2.me/theorems/9e33c275-3c09-4eca-9586-89c97c3aabb9
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_38.hex_df.Def_dusart_mesh_upper_group579_part00
import Definitions.hex_38.hex_32.Def_dusart_mesh_upper_group579_part01
import Definitions.hex_6f.hex_6c.Def_dusart_mesh_upper_group579_part02
import Definitions.hex_e2.hex_b0.Def_dusart_mesh_upper_group579_part03
import Definitions.hex_97.hex_99.Def_dusart_mesh_upper_group579_part04
import Definitions.hex_39.hex_63.Def_dusart_mesh_upper_group579_part05
import Definitions.hex_e1.hex_54.Def_dusart_mesh_upper_group579_part06
import Definitions.hex_7e.hex_39.Def_dusart_mesh_upper_group579_part07
import Definitions.hex_df.hex_c0.Def_dusart_mesh_upper_group579_part08
import Definitions.hex_69.hex_20.Def_dusart_mesh_upper_group579_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g579 : DusartNumeric.GenericSpec 8102732032 8119509248 8102654475637164 8119422376195915 := by
 intro S step compose
 exact (compose (g579_part0 S step @compose) (compose (g579_part1 S step @compose) (compose (g579_part2 S step @compose) (compose (g579_part3 S step @compose) (compose (g579_part4 S step @compose) (compose (g579_part5 S step @compose) (compose (g579_part6 S step @compose) (compose (g579_part7 S step @compose) (compose (g579_part8 S step @compose) (g579_part9 S step @compose))))))))))
end DusartFinitePlain


