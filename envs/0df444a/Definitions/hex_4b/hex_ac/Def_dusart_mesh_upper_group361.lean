-- Prove2me | Definitions.hex_4b.hex_ac.Def_dusart_mesh_upper_group361
-- name    : dusart_mesh_upper_group361
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:34:26.087973+00:00
-- url     : https://prove2.me/theorems/4bacf804-ca94-47fb-b997-29dfc285ef64
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_58.hex_ad.Def_dusart_mesh_upper_group361_part00
import Definitions.hex_bc.hex_07.Def_dusart_mesh_upper_group361_part01
import Definitions.hex_41.hex_fc.Def_dusart_mesh_upper_group361_part02
import Definitions.hex_1f.hex_2a.Def_dusart_mesh_upper_group361_part03
import Definitions.hex_db.hex_97.Def_dusart_mesh_upper_group361_part04
import Definitions.hex_cc.hex_58.Def_dusart_mesh_upper_group361_part05
import Definitions.hex_ab.hex_9f.Def_dusart_mesh_upper_group361_part06
import Definitions.hex_80.hex_96.Def_dusart_mesh_upper_group361_part07
import Definitions.hex_97.hex_63.Def_dusart_mesh_upper_group361_part08
import Definitions.hex_d5.hex_fa.Def_dusart_mesh_upper_group361_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g361 : DusartNumeric.GenericSpec 4445298944 4462076160 4445238462645194 4462013507799407 := by
 intro S step compose
 exact (compose (g361_part0 S step @compose) (compose (g361_part1 S step @compose) (compose (g361_part2 S step @compose) (compose (g361_part3 S step @compose) (compose (g361_part4 S step @compose) (compose (g361_part5 S step @compose) (compose (g361_part6 S step @compose) (compose (g361_part7 S step @compose) (compose (g361_part8 S step @compose) (g361_part9 S step @compose))))))))))
end DusartFinitePlain


