-- Prove2me | Definitions.hex_3e.hex_6f.Def_dusart_mesh_upper_group511
-- name    : dusart_mesh_upper_group511
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:02:25.472363+00:00
-- url     : https://prove2.me/theorems/3e6f854a-5f03-4f07-ade5-18df1e0783e7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_5b.hex_d0.Def_dusart_mesh_upper_group511_part00
import Definitions.hex_40.hex_4e.Def_dusart_mesh_upper_group511_part01
import Definitions.hex_71.hex_58.Def_dusart_mesh_upper_group511_part02
import Definitions.hex_8c.hex_3c.Def_dusart_mesh_upper_group511_part03
import Definitions.hex_bd.hex_47.Def_dusart_mesh_upper_group511_part04
import Definitions.hex_48.hex_b5.Def_dusart_mesh_upper_group511_part05
import Definitions.hex_52.hex_bd.Def_dusart_mesh_upper_group511_part06
import Definitions.hex_ac.hex_af.Def_dusart_mesh_upper_group511_part07
import Definitions.hex_7f.hex_1b.Def_dusart_mesh_upper_group511_part08
import Definitions.hex_3b.hex_4d.Def_dusart_mesh_upper_group511_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g511 : DusartNumeric.GenericSpec 6961881344 6978658560 6961794975462764 6978574684952288 := by
 intro S step compose
 exact (compose (g511_part0 S step @compose) (compose (g511_part1 S step @compose) (compose (g511_part2 S step @compose) (compose (g511_part3 S step @compose) (compose (g511_part4 S step @compose) (compose (g511_part5 S step @compose) (compose (g511_part6 S step @compose) (compose (g511_part7 S step @compose) (compose (g511_part8 S step @compose) (g511_part9 S step @compose))))))))))
end DusartFinitePlain


