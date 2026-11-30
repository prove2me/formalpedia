-- Prove2me | Definitions.hex_39.hex_25.Def_dusart_mesh_upper_group671
-- name    : dusart_mesh_upper_group671
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:14:46.950331+00:00
-- url     : https://prove2.me/theorems/3925dfe8-e8a7-4198-962d-5ee7facf31c5
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_1e.hex_3c.Def_dusart_mesh_upper_group671_part00
import Definitions.hex_9f.hex_c0.Def_dusart_mesh_upper_group671_part01
import Definitions.hex_81.hex_99.Def_dusart_mesh_upper_group671_part02
import Definitions.hex_fb.hex_51.Def_dusart_mesh_upper_group671_part03
import Definitions.hex_e6.hex_ab.Def_dusart_mesh_upper_group671_part04
import Definitions.hex_e7.hex_48.Def_dusart_mesh_upper_group671_part05
import Definitions.hex_0e.hex_21.Def_dusart_mesh_upper_group671_part06
import Definitions.hex_aa.hex_0c.Def_dusart_mesh_upper_group671_part07
import Definitions.hex_d1.hex_d8.Def_dusart_mesh_upper_group671_part08
import Definitions.hex_89.hex_23.Def_dusart_mesh_upper_group671_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g671 : DusartNumeric.GenericSpec 9646235904 9663013120 9646147245856808 9662936651771238 := by
 intro S step compose
 exact (compose (g671_part0 S step @compose) (compose (g671_part1 S step @compose) (compose (g671_part2 S step @compose) (compose (g671_part3 S step @compose) (compose (g671_part4 S step @compose) (compose (g671_part5 S step @compose) (compose (g671_part6 S step @compose) (compose (g671_part7 S step @compose) (compose (g671_part8 S step @compose) (g671_part9 S step @compose))))))))))
end DusartFinitePlain


