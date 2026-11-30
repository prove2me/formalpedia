-- Prove2me | Definitions.hex_14.hex_a0.Def_dusart_mesh_upper_group383
-- name    : dusart_mesh_upper_group383
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:38:41.881774+00:00
-- url     : https://prove2.me/theorems/14a01ccb-a3e2-46c5-96e4-04ac557b255d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_17.hex_39.Def_dusart_mesh_upper_group383_part00
import Definitions.hex_e0.hex_cf.Def_dusart_mesh_upper_group383_part01
import Definitions.hex_18.hex_55.Def_dusart_mesh_upper_group383_part02
import Definitions.hex_71.hex_d4.Def_dusart_mesh_upper_group383_part03
import Definitions.hex_b2.hex_cd.Def_dusart_mesh_upper_group383_part04
import Definitions.hex_f5.hex_2a.Def_dusart_mesh_upper_group383_part05
import Definitions.hex_9f.hex_a6.Def_dusart_mesh_upper_group383_part06
import Definitions.hex_63.hex_26.Def_dusart_mesh_upper_group383_part07
import Definitions.hex_bd.hex_04.Def_dusart_mesh_upper_group383_part08
import Definitions.hex_c7.hex_25.Def_dusart_mesh_upper_group383_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g383 : DusartNumeric.GenericSpec 4814397696 4831174912 4814343416307766 4831110639262732 := by
 intro S step compose
 exact (compose (g383_part0 S step @compose) (compose (g383_part1 S step @compose) (compose (g383_part2 S step @compose) (compose (g383_part3 S step @compose) (compose (g383_part4 S step @compose) (compose (g383_part5 S step @compose) (compose (g383_part6 S step @compose) (compose (g383_part7 S step @compose) (compose (g383_part8 S step @compose) (g383_part9 S step @compose))))))))))
end DusartFinitePlain


