-- Prove2me | Definitions.hex_d9.hex_d8.Def_dusart_mesh_upper_group342
-- name    : dusart_mesh_upper_group342
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:31:12.29403+00:00
-- url     : https://prove2.me/theorems/d9d80239-b954-42d1-bea4-a289d8aa2357
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_53.hex_04.Def_dusart_mesh_upper_group342_part00
import Definitions.hex_1f.hex_31.Def_dusart_mesh_upper_group342_part01
import Definitions.hex_c6.hex_40.Def_dusart_mesh_upper_group342_part02
import Definitions.hex_03.hex_fb.Def_dusart_mesh_upper_group342_part03
import Definitions.hex_58.hex_4e.Def_dusart_mesh_upper_group342_part04
import Definitions.hex_e9.hex_11.Def_dusart_mesh_upper_group342_part05
import Definitions.hex_9b.hex_31.Def_dusart_mesh_upper_group342_part06
import Definitions.hex_be.hex_6f.Def_dusart_mesh_upper_group342_part07
import Definitions.hex_3a.hex_d2.Def_dusart_mesh_upper_group342_part08
import Definitions.hex_c0.hex_72.Def_dusart_mesh_upper_group342_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g342 : DusartNumeric.GenericSpec 4126531840 4143309056 4126473882622560 4143248562823574 := by
 intro S step compose
 exact (compose (g342_part0 S step @compose) (compose (g342_part1 S step @compose) (compose (g342_part2 S step @compose) (compose (g342_part3 S step @compose) (compose (g342_part4 S step @compose) (compose (g342_part5 S step @compose) (compose (g342_part6 S step @compose) (compose (g342_part7 S step @compose) (compose (g342_part8 S step @compose) (g342_part9 S step @compose))))))))))
end DusartFinitePlain


