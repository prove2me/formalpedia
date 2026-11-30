-- Prove2me | Definitions.hex_95.hex_0d.Def_dusart_mesh_upper_group669
-- name    : dusart_mesh_upper_group669
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:13:17.162512+00:00
-- url     : https://prove2.me/theorems/950d1d22-6282-46d4-82aa-f5ae9f9db786
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e8.hex_7e.Def_dusart_mesh_upper_group669_part00
import Definitions.hex_c7.hex_f9.Def_dusart_mesh_upper_group669_part01
import Definitions.hex_55.hex_bc.Def_dusart_mesh_upper_group669_part02
import Definitions.hex_09.hex_94.Def_dusart_mesh_upper_group669_part03
import Definitions.hex_a0.hex_6c.Def_dusart_mesh_upper_group669_part04
import Definitions.hex_a1.hex_69.Def_dusart_mesh_upper_group669_part05
import Definitions.hex_2a.hex_49.Def_dusart_mesh_upper_group669_part06
import Definitions.hex_dd.hex_62.Def_dusart_mesh_upper_group669_part07
import Definitions.hex_80.hex_7e.Def_dusart_mesh_upper_group669_part08
import Definitions.hex_29.hex_6c.Def_dusart_mesh_upper_group669_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g669 : DusartNumeric.GenericSpec 9612681472 9629458688 9612594523410731 9629386191257659 := by
 intro S step compose
 exact (compose (g669_part0 S step @compose) (compose (g669_part1 S step @compose) (compose (g669_part2 S step @compose) (compose (g669_part3 S step @compose) (compose (g669_part4 S step @compose) (compose (g669_part5 S step @compose) (compose (g669_part6 S step @compose) (compose (g669_part7 S step @compose) (compose (g669_part8 S step @compose) (g669_part9 S step @compose))))))))))
end DusartFinitePlain


