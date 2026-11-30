-- Prove2me | Definitions.hex_58.hex_2c.Def_dusart_mesh_upper_group520
-- name    : dusart_mesh_upper_group520
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:56:16.959656+00:00
-- url     : https://prove2.me/theorems/582c24a7-a780-4e03-a496-2fbb43fd1355
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_df.hex_05.Def_dusart_mesh_upper_group520_part00
import Definitions.hex_c9.hex_05.Def_dusart_mesh_upper_group520_part01
import Definitions.hex_23.hex_5a.Def_dusart_mesh_upper_group520_part02
import Definitions.hex_1f.hex_e2.Def_dusart_mesh_upper_group520_part03
import Definitions.hex_4a.hex_4d.Def_dusart_mesh_upper_group520_part04
import Definitions.hex_3a.hex_1a.Def_dusart_mesh_upper_group520_part05
import Definitions.hex_f6.hex_37.Def_dusart_mesh_upper_group520_part06
import Definitions.hex_9b.hex_6a.Def_dusart_mesh_upper_group520_part07
import Definitions.hex_75.hex_71.Def_dusart_mesh_upper_group520_part08
import Definitions.hex_a7.hex_d7.Def_dusart_mesh_upper_group520_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g520 : DusartNumeric.GenericSpec 7112876288 7129653504 7112815999221692 7129598440326867 := by
 intro S step compose
 exact (compose (g520_part0 S step @compose) (compose (g520_part1 S step @compose) (compose (g520_part2 S step @compose) (compose (g520_part3 S step @compose) (compose (g520_part4 S step @compose) (compose (g520_part5 S step @compose) (compose (g520_part6 S step @compose) (compose (g520_part7 S step @compose) (compose (g520_part8 S step @compose) (g520_part9 S step @compose))))))))))
end DusartFinitePlain


