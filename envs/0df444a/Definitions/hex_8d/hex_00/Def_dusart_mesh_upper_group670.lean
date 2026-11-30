-- Prove2me | Definitions.hex_8d.hex_00.Def_dusart_mesh_upper_group670
-- name    : dusart_mesh_upper_group670
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:14:48.313768+00:00
-- url     : https://prove2.me/theorems/8d0008a3-ea61-45ab-8dbd-e571b57cfbbd
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_4c.hex_b2.Def_dusart_mesh_upper_group670_part00
import Definitions.hex_04.hex_40.Def_dusart_mesh_upper_group670_part01
import Definitions.hex_c0.hex_1f.Def_dusart_mesh_upper_group670_part02
import Definitions.hex_d1.hex_6c.Def_dusart_mesh_upper_group670_part03
import Definitions.hex_53.hex_13.Def_dusart_mesh_upper_group670_part04
import Definitions.hex_61.hex_dc.Def_dusart_mesh_upper_group670_part05
import Definitions.hex_f7.hex_aa.Def_dusart_mesh_upper_group670_part06
import Definitions.hex_c9.hex_79.Def_dusart_mesh_upper_group670_part07
import Definitions.hex_6e.hex_3d.Def_dusart_mesh_upper_group670_part08
import Definitions.hex_be.hex_dd.Def_dusart_mesh_upper_group670_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g670 : DusartNumeric.GenericSpec 9629458688 9646235904 9629386191257659 9646147245856808 := by
 intro S step compose
 exact (compose (g670_part0 S step @compose) (compose (g670_part1 S step @compose) (compose (g670_part2 S step @compose) (compose (g670_part3 S step @compose) (compose (g670_part4 S step @compose) (compose (g670_part5 S step @compose) (compose (g670_part6 S step @compose) (compose (g670_part7 S step @compose) (compose (g670_part8 S step @compose) (g670_part9 S step @compose))))))))))
end DusartFinitePlain


