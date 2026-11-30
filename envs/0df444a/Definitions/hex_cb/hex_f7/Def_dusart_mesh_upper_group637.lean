-- Prove2me | Definitions.hex_cb.hex_f7.Def_dusart_mesh_upper_group637
-- name    : dusart_mesh_upper_group637
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:07:38.621365+00:00
-- url     : https://prove2.me/theorems/cbf70167-abcf-4a2d-9ab7-9ab8f5dabe54
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ed.hex_f5.Def_dusart_mesh_upper_group637_part00
import Definitions.hex_56.hex_76.Def_dusart_mesh_upper_group637_part01
import Definitions.hex_cc.hex_5d.Def_dusart_mesh_upper_group637_part02
import Definitions.hex_0e.hex_bc.Def_dusart_mesh_upper_group637_part03
import Definitions.hex_99.hex_2f.Def_dusart_mesh_upper_group637_part04
import Definitions.hex_0c.hex_2c.Def_dusart_mesh_upper_group637_part05
import Definitions.hex_f8.hex_3a.Def_dusart_mesh_upper_group637_part06
import Definitions.hex_fe.hex_25.Def_dusart_mesh_upper_group637_part07
import Definitions.hex_6d.hex_a8.Def_dusart_mesh_upper_group637_part08
import Definitions.hex_65.hex_65.Def_dusart_mesh_upper_group637_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g637 : DusartNumeric.GenericSpec 9075810560 9092587776 9075717750135580 9092501640137034 := by
 intro S step compose
 exact (compose (g637_part0 S step @compose) (compose (g637_part1 S step @compose) (compose (g637_part2 S step @compose) (compose (g637_part3 S step @compose) (compose (g637_part4 S step @compose) (compose (g637_part5 S step @compose) (compose (g637_part6 S step @compose) (compose (g637_part7 S step @compose) (compose (g637_part8 S step @compose) (g637_part9 S step @compose))))))))))
end DusartFinitePlain


