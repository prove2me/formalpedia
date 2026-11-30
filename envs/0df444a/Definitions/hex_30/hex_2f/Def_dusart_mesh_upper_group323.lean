-- Prove2me | Definitions.hex_30.hex_2f.Def_dusart_mesh_upper_group323
-- name    : dusart_mesh_upper_group323
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:26:05.97702+00:00
-- url     : https://prove2.me/theorems/302f8ef8-cdd6-40b3-a4a4-0818ef727e76
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_84.hex_6a.Def_dusart_mesh_upper_group323_part00
import Definitions.hex_24.hex_2c.Def_dusart_mesh_upper_group323_part01
import Definitions.hex_0b.hex_5d.Def_dusart_mesh_upper_group323_part02
import Definitions.hex_00.hex_24.Def_dusart_mesh_upper_group323_part03
import Definitions.hex_47.hex_4e.Def_dusart_mesh_upper_group323_part04
import Definitions.hex_20.hex_b4.Def_dusart_mesh_upper_group323_part05
import Definitions.hex_c8.hex_7a.Def_dusart_mesh_upper_group323_part06
import Definitions.hex_85.hex_07.Def_dusart_mesh_upper_group323_part07
import Definitions.hex_89.hex_3b.Def_dusart_mesh_upper_group323_part08
import Definitions.hex_93.hex_ba.Def_dusart_mesh_upper_group323_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g323 : DusartNumeric.GenericSpec 3807764736 3824541952 3807738705948875 3824515489950870 := by
 intro S step compose
 exact (compose (g323_part0 S step @compose) (compose (g323_part1 S step @compose) (compose (g323_part2 S step @compose) (compose (g323_part3 S step @compose) (compose (g323_part4 S step @compose) (compose (g323_part5 S step @compose) (compose (g323_part6 S step @compose) (compose (g323_part7 S step @compose) (compose (g323_part8 S step @compose) (g323_part9 S step @compose))))))))))
end DusartFinitePlain


