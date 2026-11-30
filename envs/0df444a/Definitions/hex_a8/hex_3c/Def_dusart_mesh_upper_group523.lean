-- Prove2me | Definitions.hex_a8.hex_3c.Def_dusart_mesh_upper_group523
-- name    : dusart_mesh_upper_group523
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:56:05.705978+00:00
-- url     : https://prove2.me/theorems/a83ce2a8-579b-416e-a2e9-3168160ad198
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d6.hex_81.Def_dusart_mesh_upper_group523_part00
import Definitions.hex_dc.hex_56.Def_dusart_mesh_upper_group523_part01
import Definitions.hex_3d.hex_5c.Def_dusart_mesh_upper_group523_part02
import Definitions.hex_88.hex_62.Def_dusart_mesh_upper_group523_part03
import Definitions.hex_bf.hex_25.Def_dusart_mesh_upper_group523_part04
import Definitions.hex_d4.hex_a2.Def_dusart_mesh_upper_group523_part05
import Definitions.hex_87.hex_f3.Def_dusart_mesh_upper_group523_part06
import Definitions.hex_d1.hex_13.Def_dusart_mesh_upper_group523_part07
import Definitions.hex_dd.hex_3e.Def_dusart_mesh_upper_group523_part08
import Definitions.hex_e6.hex_5b.Def_dusart_mesh_upper_group523_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g523 : DusartNumeric.GenericSpec 7163207936 7179985152 7163138611183722 7179908333326850 := by
 intro S step compose
 exact (compose (g523_part0 S step @compose) (compose (g523_part1 S step @compose) (compose (g523_part2 S step @compose) (compose (g523_part3 S step @compose) (compose (g523_part4 S step @compose) (compose (g523_part5 S step @compose) (compose (g523_part6 S step @compose) (compose (g523_part7 S step @compose) (compose (g523_part8 S step @compose) (g523_part9 S step @compose))))))))))
end DusartFinitePlain


