-- Prove2me | Definitions.hex_8e.hex_9c.Def_dusart_mesh_upper_group577
-- name    : dusart_mesh_upper_group577
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:03:25.221465+00:00
-- url     : https://prove2.me/theorems/8e9c6646-2113-4979-ad7f-6a0134a180d2
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_6d.hex_4a.Def_dusart_mesh_upper_group577_part00
import Definitions.hex_0d.hex_19.Def_dusart_mesh_upper_group577_part01
import Definitions.hex_0e.hex_60.Def_dusart_mesh_upper_group577_part02
import Definitions.hex_11.hex_68.Def_dusart_mesh_upper_group577_part03
import Definitions.hex_67.hex_ea.Def_dusart_mesh_upper_group577_part04
import Definitions.hex_51.hex_b6.Def_dusart_mesh_upper_group577_part05
import Definitions.hex_72.hex_72.Def_dusart_mesh_upper_group577_part06
import Definitions.hex_78.hex_60.Def_dusart_mesh_upper_group577_part07
import Definitions.hex_9d.hex_29.Def_dusart_mesh_upper_group577_part08
import Definitions.hex_c3.hex_77.Def_dusart_mesh_upper_group577_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g577 : DusartNumeric.GenericSpec 8069177600 8085954816 8069086353756685 8085876050466959 := by
 intro S step compose
 exact (compose (g577_part0 S step @compose) (compose (g577_part1 S step @compose) (compose (g577_part2 S step @compose) (compose (g577_part3 S step @compose) (compose (g577_part4 S step @compose) (compose (g577_part5 S step @compose) (compose (g577_part6 S step @compose) (compose (g577_part7 S step @compose) (compose (g577_part8 S step @compose) (g577_part9 S step @compose))))))))))
end DusartFinitePlain


