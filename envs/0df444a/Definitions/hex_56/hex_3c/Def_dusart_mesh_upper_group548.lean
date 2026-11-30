-- Prove2me | Definitions.hex_56.hex_3c.Def_dusart_mesh_upper_group548
-- name    : dusart_mesh_upper_group548
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:59:58.055078+00:00
-- url     : https://prove2.me/theorems/563c1cf9-bc5a-402d-89ad-dc03df188f75
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_21.hex_c8.Def_dusart_mesh_upper_group548_part00
import Definitions.hex_58.hex_71.Def_dusart_mesh_upper_group548_part01
import Definitions.hex_eb.hex_05.Def_dusart_mesh_upper_group548_part02
import Definitions.hex_12.hex_77.Def_dusart_mesh_upper_group548_part03
import Definitions.hex_bd.hex_d4.Def_dusart_mesh_upper_group548_part04
import Definitions.hex_76.hex_b1.Def_dusart_mesh_upper_group548_part05
import Definitions.hex_7d.hex_5b.Def_dusart_mesh_upper_group548_part06
import Definitions.hex_24.hex_40.Def_dusart_mesh_upper_group548_part07
import Definitions.hex_db.hex_81.Def_dusart_mesh_upper_group548_part08
import Definitions.hex_fe.hex_9c.Def_dusart_mesh_upper_group548_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g548 : DusartNumeric.GenericSpec 7582638336 7599415552 7582535886961901 7599306001653584 := by
 intro S step compose
 exact (compose (g548_part0 S step @compose) (compose (g548_part1 S step @compose) (compose (g548_part2 S step @compose) (compose (g548_part3 S step @compose) (compose (g548_part4 S step @compose) (compose (g548_part5 S step @compose) (compose (g548_part6 S step @compose) (compose (g548_part7 S step @compose) (compose (g548_part8 S step @compose) (g548_part9 S step @compose))))))))))
end DusartFinitePlain


