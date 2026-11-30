-- Prove2me | Definitions.hex_62.hex_33.Def_dusart_mesh_upper_group515
-- name    : dusart_mesh_upper_group515
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:57:16.538055+00:00
-- url     : https://prove2.me/theorems/623337c1-f636-4330-8db0-b85422b3900b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_3f.hex_1b.Def_dusart_mesh_upper_group515_part00
import Definitions.hex_85.hex_6d.Def_dusart_mesh_upper_group515_part01
import Definitions.hex_5a.hex_82.Def_dusart_mesh_upper_group515_part02
import Definitions.hex_43.hex_60.Def_dusart_mesh_upper_group515_part03
import Definitions.hex_6b.hex_38.Def_dusart_mesh_upper_group515_part04
import Definitions.hex_4b.hex_eb.Def_dusart_mesh_upper_group515_part05
import Definitions.hex_61.hex_e3.Def_dusart_mesh_upper_group515_part06
import Definitions.hex_d2.hex_01.Def_dusart_mesh_upper_group515_part07
import Definitions.hex_02.hex_80.Def_dusart_mesh_upper_group515_part08
import Definitions.hex_f0.hex_a5.Def_dusart_mesh_upper_group515_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g515 : DusartNumeric.GenericSpec 7028990208 7045767424 7028920621760032 7045692369120385 := by
 intro S step compose
 exact (compose (g515_part0 S step @compose) (compose (g515_part1 S step @compose) (compose (g515_part2 S step @compose) (compose (g515_part3 S step @compose) (compose (g515_part4 S step @compose) (compose (g515_part5 S step @compose) (compose (g515_part6 S step @compose) (compose (g515_part7 S step @compose) (compose (g515_part8 S step @compose) (g515_part9 S step @compose))))))))))
end DusartFinitePlain


