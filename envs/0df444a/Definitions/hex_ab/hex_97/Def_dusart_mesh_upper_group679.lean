-- Prove2me | Definitions.hex_ab.hex_97.Def_dusart_mesh_upper_group679
-- name    : dusart_mesh_upper_group679
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:16:44.485992+00:00
-- url     : https://prove2.me/theorems/ab973f95-43fc-42df-8681-ad42330a94b9
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_59.hex_b4.Def_dusart_mesh_upper_group679_part00
import Definitions.hex_1b.hex_a1.Def_dusart_mesh_upper_group679_part01
import Definitions.hex_48.hex_b6.Def_dusart_mesh_upper_group679_part02
import Definitions.hex_8e.hex_e6.Def_dusart_mesh_upper_group679_part03
import Definitions.hex_a5.hex_b7.Def_dusart_mesh_upper_group679_part04
import Definitions.hex_a5.hex_58.Def_dusart_mesh_upper_group679_part05
import Definitions.hex_32.hex_ba.Def_dusart_mesh_upper_group679_part06
import Definitions.hex_cb.hex_f9.Def_dusart_mesh_upper_group679_part07
import Definitions.hex_83.hex_e9.Def_dusart_mesh_upper_group679_part08
import Definitions.hex_e2.hex_1e.Def_dusart_mesh_upper_group679_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g679 : DusartNumeric.GenericSpec 9780453632 9797230848 9780401294627483 9797183759189300 := by
 intro S step compose
 exact (compose (g679_part0 S step @compose) (compose (g679_part1 S step @compose) (compose (g679_part2 S step @compose) (compose (g679_part3 S step @compose) (compose (g679_part4 S step @compose) (compose (g679_part5 S step @compose) (compose (g679_part6 S step @compose) (compose (g679_part7 S step @compose) (compose (g679_part8 S step @compose) (g679_part9 S step @compose))))))))))
end DusartFinitePlain


