-- Prove2me | Definitions.hex_ab.hex_fb.Def_dusart_mesh_upper_group381
-- name    : dusart_mesh_upper_group381
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:36:40.568973+00:00
-- url     : https://prove2.me/theorems/abfba998-816a-454b-b533-6039dfae7b4a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d1.hex_4b.Def_dusart_mesh_upper_group381_part00
import Definitions.hex_51.hex_93.Def_dusart_mesh_upper_group381_part01
import Definitions.hex_4e.hex_55.Def_dusart_mesh_upper_group381_part02
import Definitions.hex_57.hex_b6.Def_dusart_mesh_upper_group381_part03
import Definitions.hex_64.hex_e8.Def_dusart_mesh_upper_group381_part04
import Definitions.hex_ba.hex_77.Def_dusart_mesh_upper_group381_part05
import Definitions.hex_9c.hex_b5.Def_dusart_mesh_upper_group381_part06
import Definitions.hex_4a.hex_7b.Def_dusart_mesh_upper_group381_part07
import Definitions.hex_6e.hex_eb.Def_dusart_mesh_upper_group381_part08
import Definitions.hex_9e.hex_10.Def_dusart_mesh_upper_group381_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g381 : DusartNumeric.GenericSpec 4780843264 4797620480 4780778254784307 4797564278005869 := by
 intro S step compose
 exact (compose (g381_part0 S step @compose) (compose (g381_part1 S step @compose) (compose (g381_part2 S step @compose) (compose (g381_part3 S step @compose) (compose (g381_part4 S step @compose) (compose (g381_part5 S step @compose) (compose (g381_part6 S step @compose) (compose (g381_part7 S step @compose) (compose (g381_part8 S step @compose) (g381_part9 S step @compose))))))))))
end DusartFinitePlain


