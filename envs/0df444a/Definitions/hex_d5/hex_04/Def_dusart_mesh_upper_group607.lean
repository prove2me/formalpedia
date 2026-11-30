-- Prove2me | Definitions.hex_d5.hex_04.Def_dusart_mesh_upper_group607
-- name    : dusart_mesh_upper_group607
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:02:49.604119+00:00
-- url     : https://prove2.me/theorems/d50485dc-8e40-42f7-8a01-962b21683112
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_cc.hex_38.Def_dusart_mesh_upper_group607_part00
import Definitions.hex_0a.hex_c2.Def_dusart_mesh_upper_group607_part01
import Definitions.hex_01.hex_fe.Def_dusart_mesh_upper_group607_part02
import Definitions.hex_7a.hex_96.Def_dusart_mesh_upper_group607_part03
import Definitions.hex_89.hex_37.Def_dusart_mesh_upper_group607_part04
import Definitions.hex_04.hex_b4.Def_dusart_mesh_upper_group607_part05
import Definitions.hex_d6.hex_df.Def_dusart_mesh_upper_group607_part06
import Definitions.hex_de.hex_7a.Def_dusart_mesh_upper_group607_part07
import Definitions.hex_af.hex_d6.Def_dusart_mesh_upper_group607_part08
import Definitions.hex_09.hex_6e.Def_dusart_mesh_upper_group607_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g607 : DusartNumeric.GenericSpec 8572494080 8589271296 8572442162285368 8589207500287043 := by
 intro S step compose
 exact (compose (g607_part0 S step @compose) (compose (g607_part1 S step @compose) (compose (g607_part2 S step @compose) (compose (g607_part3 S step @compose) (compose (g607_part4 S step @compose) (compose (g607_part5 S step @compose) (compose (g607_part6 S step @compose) (compose (g607_part7 S step @compose) (compose (g607_part8 S step @compose) (g607_part9 S step @compose))))))))))
end DusartFinitePlain


