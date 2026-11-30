-- Prove2me | Definitions.hex_0e.hex_b6.Def_dusart_mesh_upper_group595
-- name    : dusart_mesh_upper_group595
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:04:17.479004+00:00
-- url     : https://prove2.me/theorems/0eb6111c-513f-4e33-9fb0-72029accba64
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_05.hex_0b.Def_dusart_mesh_upper_group595_part00
import Definitions.hex_48.hex_37.Def_dusart_mesh_upper_group595_part01
import Definitions.hex_40.hex_04.Def_dusart_mesh_upper_group595_part02
import Definitions.hex_9e.hex_a3.Def_dusart_mesh_upper_group595_part03
import Definitions.hex_b2.hex_d1.Def_dusart_mesh_upper_group595_part04
import Definitions.hex_ff.hex_ef.Def_dusart_mesh_upper_group595_part05
import Definitions.hex_36.hex_b7.Def_dusart_mesh_upper_group595_part06
import Definitions.hex_68.hex_37.Def_dusart_mesh_upper_group595_part07
import Definitions.hex_d4.hex_78.Def_dusart_mesh_upper_group595_part08
import Definitions.hex_0c.hex_77.Def_dusart_mesh_upper_group595_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g595 : DusartNumeric.GenericSpec 8371167488 8387944704 8371109470543241 8387876049789313 := by
 intro S step compose
 exact (compose (g595_part0 S step @compose) (compose (g595_part1 S step @compose) (compose (g595_part2 S step @compose) (compose (g595_part3 S step @compose) (compose (g595_part4 S step @compose) (compose (g595_part5 S step @compose) (compose (g595_part6 S step @compose) (compose (g595_part7 S step @compose) (compose (g595_part8 S step @compose) (g595_part9 S step @compose))))))))))
end DusartFinitePlain


