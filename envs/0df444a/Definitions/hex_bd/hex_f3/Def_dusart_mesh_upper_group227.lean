-- Prove2me | Definitions.hex_bd.hex_f3.Def_dusart_mesh_upper_group227
-- name    : dusart_mesh_upper_group227
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:00:38.975343+00:00
-- url     : https://prove2.me/theorems/bdf39778-899c-4cd4-88e0-272bd3fbe004
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_89.hex_6a.Def_dusart_mesh_upper_group227_part00
import Definitions.hex_b2.hex_76.Def_dusart_mesh_upper_group227_part01
import Definitions.hex_00.hex_fc.Def_dusart_mesh_upper_group227_part02
import Definitions.hex_e4.hex_00.Def_dusart_mesh_upper_group227_part03
import Definitions.hex_0c.hex_60.Def_dusart_mesh_upper_group227_part04
import Definitions.hex_22.hex_31.Def_dusart_mesh_upper_group227_part05
import Definitions.hex_51.hex_7a.Def_dusart_mesh_upper_group227_part06
import Definitions.hex_c8.hex_56.Def_dusart_mesh_upper_group227_part07
import Definitions.hex_35.hex_b6.Def_dusart_mesh_upper_group227_part08
import Definitions.hex_53.hex_55.Def_dusart_mesh_upper_group227_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g227 : DusartNumeric.GenericSpec 2197152000 2213929216 2197108016759433 2213878125243302 := by
 intro S step compose
 exact (compose (g227_part0 S step @compose) (compose (g227_part1 S step @compose) (compose (g227_part2 S step @compose) (compose (g227_part3 S step @compose) (compose (g227_part4 S step @compose) (compose (g227_part5 S step @compose) (compose (g227_part6 S step @compose) (compose (g227_part7 S step @compose) (compose (g227_part8 S step @compose) (g227_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g227


