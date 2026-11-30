-- Prove2me | Definitions.hex_52.hex_bc.Def_dusart_mesh_upper_group366
-- name    : dusart_mesh_upper_group366
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:34:48.179987+00:00
-- url     : https://prove2.me/theorems/52bc41c2-c42e-46c0-a231-15b15c396b0b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_bf.hex_6f.Def_dusart_mesh_upper_group366_part00
import Definitions.hex_07.hex_8a.Def_dusart_mesh_upper_group366_part01
import Definitions.hex_74.hex_a5.Def_dusart_mesh_upper_group366_part02
import Definitions.hex_df.hex_a8.Def_dusart_mesh_upper_group366_part03
import Definitions.hex_87.hex_41.Def_dusart_mesh_upper_group366_part04
import Definitions.hex_6c.hex_2f.Def_dusart_mesh_upper_group366_part05
import Definitions.hex_cb.hex_9d.Def_dusart_mesh_upper_group366_part06
import Definitions.hex_f4.hex_dd.Def_dusart_mesh_upper_group366_part07
import Definitions.hex_e4.hex_39.Def_dusart_mesh_upper_group366_part08
import Definitions.hex_87.hex_1c.Def_dusart_mesh_upper_group366_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g366 : DusartNumeric.GenericSpec 4529185024 4545962240 4529118945390449 4545896026981128 := by
 intro S step compose
 exact (compose (g366_part0 S step @compose) (compose (g366_part1 S step @compose) (compose (g366_part2 S step @compose) (compose (g366_part3 S step @compose) (compose (g366_part4 S step @compose) (compose (g366_part5 S step @compose) (compose (g366_part6 S step @compose) (compose (g366_part7 S step @compose) (compose (g366_part8 S step @compose) (g366_part9 S step @compose))))))))))
end DusartFinitePlain


