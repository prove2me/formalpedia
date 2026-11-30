-- Prove2me | Definitions.hex_46.hex_41.Def_dusart_mesh_upper_group565
-- name    : dusart_mesh_upper_group565
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:58:48.768995+00:00
-- url     : https://prove2.me/theorems/4641deb7-8138-4885-91fd-55f54493d498
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b8.hex_14.Def_dusart_mesh_upper_group565_part00
import Definitions.hex_d9.hex_ae.Def_dusart_mesh_upper_group565_part01
import Definitions.hex_9e.hex_7f.Def_dusart_mesh_upper_group565_part02
import Definitions.hex_44.hex_7e.Def_dusart_mesh_upper_group565_part03
import Definitions.hex_d2.hex_9a.Def_dusart_mesh_upper_group565_part04
import Definitions.hex_ac.hex_99.Def_dusart_mesh_upper_group565_part05
import Definitions.hex_79.hex_ed.Def_dusart_mesh_upper_group565_part06
import Definitions.hex_a5.hex_65.Def_dusart_mesh_upper_group565_part07
import Definitions.hex_d7.hex_8b.Def_dusart_mesh_upper_group565_part08
import Definitions.hex_b1.hex_ec.Def_dusart_mesh_upper_group565_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g565 : DusartNumeric.GenericSpec 7867851008 7884628224 7867743125277874 7884507249958122 := by
 intro S step compose
 exact (compose (g565_part0 S step @compose) (compose (g565_part1 S step @compose) (compose (g565_part2 S step @compose) (compose (g565_part3 S step @compose) (compose (g565_part4 S step @compose) (compose (g565_part5 S step @compose) (compose (g565_part6 S step @compose) (compose (g565_part7 S step @compose) (compose (g565_part8 S step @compose) (g565_part9 S step @compose))))))))))
end DusartFinitePlain


