-- Prove2me | Definitions.hex_9c.hex_b9.Def_dusart_mesh_upper_group359
-- name    : dusart_mesh_upper_group359
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:37:30.12258+00:00
-- url     : https://prove2.me/theorems/9cb92f21-ef2c-4c65-9d26-8dd601f37999
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_84.hex_d9.Def_dusart_mesh_upper_group359_part00
import Definitions.hex_cb.hex_6c.Def_dusart_mesh_upper_group359_part01
import Definitions.hex_50.hex_91.Def_dusart_mesh_upper_group359_part02
import Definitions.hex_7d.hex_7d.Def_dusart_mesh_upper_group359_part03
import Definitions.hex_2c.hex_9c.Def_dusart_mesh_upper_group359_part04
import Definitions.hex_23.hex_1a.Def_dusart_mesh_upper_group359_part05
import Definitions.hex_10.hex_8e.Def_dusart_mesh_upper_group359_part06
import Definitions.hex_a9.hex_54.Def_dusart_mesh_upper_group359_part07
import Definitions.hex_3f.hex_20.Def_dusart_mesh_upper_group359_part08
import Definitions.hex_ca.hex_30.Def_dusart_mesh_upper_group359_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g359 : DusartNumeric.GenericSpec 4411744512 4428521728 4411691625760306 4428469266707382 := by
 intro S step compose
 exact (compose (g359_part0 S step @compose) (compose (g359_part1 S step @compose) (compose (g359_part2 S step @compose) (compose (g359_part3 S step @compose) (compose (g359_part4 S step @compose) (compose (g359_part5 S step @compose) (compose (g359_part6 S step @compose) (compose (g359_part7 S step @compose) (compose (g359_part8 S step @compose) (g359_part9 S step @compose))))))))))
end DusartFinitePlain


