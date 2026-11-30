-- Prove2me | Definitions.hex_1a.hex_39.Def_dusart_mesh_upper_group686
-- name    : dusart_mesh_upper_group686
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:18:57.497041+00:00
-- url     : https://prove2.me/theorems/1a399d08-fb65-4c73-ad52-7ea0f0c72662
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_38.hex_a0.Def_dusart_mesh_upper_group686_part00
import Definitions.hex_0b.hex_5d.Def_dusart_mesh_upper_group686_part01
import Definitions.hex_de.hex_85.Def_dusart_mesh_upper_group686_part02
import Definitions.hex_96.hex_0a.Def_dusart_mesh_upper_group686_part03
import Definitions.hex_92.hex_8f.Def_dusart_mesh_upper_group686_part04
import Definitions.hex_6c.hex_71.Def_dusart_mesh_upper_group686_part05
import Definitions.hex_29.hex_96.Def_dusart_mesh_upper_group686_part06
import Definitions.hex_c4.hex_2a.Def_dusart_mesh_upper_group686_part07
import Definitions.hex_fe.hex_e5.Def_dusart_mesh_upper_group686_part08
import Definitions.hex_ee.hex_51.Def_dusart_mesh_upper_group686_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g686 : DusartNumeric.GenericSpec 9897894144 9914671360 9897845153727891 9914605176702541 := by
 intro S step compose
 exact (compose (g686_part0 S step @compose) (compose (g686_part1 S step @compose) (compose (g686_part2 S step @compose) (compose (g686_part3 S step @compose) (compose (g686_part4 S step @compose) (compose (g686_part5 S step @compose) (compose (g686_part6 S step @compose) (compose (g686_part7 S step @compose) (compose (g686_part8 S step @compose) (g686_part9 S step @compose))))))))))
end DusartFinitePlain


