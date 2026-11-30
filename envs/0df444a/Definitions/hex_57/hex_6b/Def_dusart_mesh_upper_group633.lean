-- Prove2me | Definitions.hex_57.hex_6b.Def_dusart_mesh_upper_group633
-- name    : dusart_mesh_upper_group633
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:05:14.651636+00:00
-- url     : https://prove2.me/theorems/576bfcc2-baaf-4c6e-b612-9a85dca36e67
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ed.hex_b3.Def_dusart_mesh_upper_group633_part00
import Definitions.hex_37.hex_cb.Def_dusart_mesh_upper_group633_part01
import Definitions.hex_58.hex_c8.Def_dusart_mesh_upper_group633_part02
import Definitions.hex_84.hex_c0.Def_dusart_mesh_upper_group633_part03
import Definitions.hex_af.hex_cc.Def_dusart_mesh_upper_group633_part04
import Definitions.hex_dc.hex_c8.Def_dusart_mesh_upper_group633_part05
import Definitions.hex_f3.hex_d9.Def_dusart_mesh_upper_group633_part06
import Definitions.hex_c4.hex_0e.Def_dusart_mesh_upper_group633_part07
import Definitions.hex_22.hex_8a.Def_dusart_mesh_upper_group633_part08
import Definitions.hex_e2.hex_0f.Def_dusart_mesh_upper_group633_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g633 : DusartNumeric.GenericSpec 9008701696 9025478912 9008609251355623 9025401009141281 := by
 intro S step compose
 exact (compose (g633_part0 S step @compose) (compose (g633_part1 S step @compose) (compose (g633_part2 S step @compose) (compose (g633_part3 S step @compose) (compose (g633_part4 S step @compose) (compose (g633_part5 S step @compose) (compose (g633_part6 S step @compose) (compose (g633_part7 S step @compose) (compose (g633_part8 S step @compose) (g633_part9 S step @compose))))))))))
end DusartFinitePlain


