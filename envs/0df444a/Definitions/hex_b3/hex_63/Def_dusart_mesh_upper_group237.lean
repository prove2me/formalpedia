-- Prove2me | Definitions.hex_b3.hex_63.Def_dusart_mesh_upper_group237
-- name    : dusart_mesh_upper_group237
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:06:51.421088+00:00
-- url     : https://prove2.me/theorems/b363a5d8-ba26-47f2-accc-eed4e114ea84
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_da.hex_24.Def_dusart_mesh_upper_group237_part00
import Definitions.hex_1f.hex_e4.Def_dusart_mesh_upper_group237_part01
import Definitions.hex_b7.hex_8d.Def_dusart_mesh_upper_group237_part02
import Definitions.hex_5b.hex_c4.Def_dusart_mesh_upper_group237_part03
import Definitions.hex_42.hex_ea.Def_dusart_mesh_upper_group237_part04
import Definitions.hex_0e.hex_e2.Def_dusart_mesh_upper_group237_part05
import Definitions.hex_3e.hex_43.Def_dusart_mesh_upper_group237_part06
import Definitions.hex_33.hex_9b.Def_dusart_mesh_upper_group237_part07
import Definitions.hex_e1.hex_a0.Def_dusart_mesh_upper_group237_part08
import Definitions.hex_8f.hex_a7.Def_dusart_mesh_upper_group237_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g237 : DusartNumeric.GenericSpec 2364924160 2381701376 2364875383755546 2381651840670648 := by
 intro S step compose
 exact (compose (g237_part0 S step @compose) (compose (g237_part1 S step @compose) (compose (g237_part2 S step @compose) (compose (g237_part3 S step @compose) (compose (g237_part4 S step @compose) (compose (g237_part5 S step @compose) (compose (g237_part6 S step @compose) (compose (g237_part7 S step @compose) (compose (g237_part8 S step @compose) (g237_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g237


