-- Prove2me | Definitions.hex_64.hex_34.Def_dusart_mesh_upper_group591
-- name    : dusart_mesh_upper_group591
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:01:11.743397+00:00
-- url     : https://prove2.me/theorems/6434fe93-3a50-4251-8d6a-5fb22c622ce1
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e2.hex_1a.Def_dusart_mesh_upper_group591_part00
import Definitions.hex_d9.hex_65.Def_dusart_mesh_upper_group591_part01
import Definitions.hex_3a.hex_3c.Def_dusart_mesh_upper_group591_part02
import Definitions.hex_e4.hex_11.Def_dusart_mesh_upper_group591_part03
import Definitions.hex_4a.hex_d9.Def_dusart_mesh_upper_group591_part04
import Definitions.hex_ac.hex_1c.Def_dusart_mesh_upper_group591_part05
import Definitions.hex_81.hex_f4.Def_dusart_mesh_upper_group591_part06
import Definitions.hex_15.hex_da.Def_dusart_mesh_upper_group591_part07
import Definitions.hex_7f.hex_f5.Def_dusart_mesh_upper_group591_part08
import Definitions.hex_63.hex_03.Def_dusart_mesh_upper_group591_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g591 : DusartNumeric.GenericSpec 8304058624 8320835840 8304000844650275 8320764150265231 := by
 intro S step compose
 exact (compose (g591_part0 S step @compose) (compose (g591_part1 S step @compose) (compose (g591_part2 S step @compose) (compose (g591_part3 S step @compose) (compose (g591_part4 S step @compose) (compose (g591_part5 S step @compose) (compose (g591_part6 S step @compose) (compose (g591_part7 S step @compose) (compose (g591_part8 S step @compose) (g591_part9 S step @compose))))))))))
end DusartFinitePlain


