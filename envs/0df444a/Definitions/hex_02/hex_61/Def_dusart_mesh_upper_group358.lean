-- Prove2me | Definitions.hex_02.hex_61.Def_dusart_mesh_upper_group358
-- name    : dusart_mesh_upper_group358
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:33:14.708072+00:00
-- url     : https://prove2.me/theorems/02612741-2086-4fab-8a95-107ad5e27833
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_24.hex_b3.Def_dusart_mesh_upper_group358_part00
import Definitions.hex_55.hex_52.Def_dusart_mesh_upper_group358_part01
import Definitions.hex_c5.hex_9f.Def_dusart_mesh_upper_group358_part02
import Definitions.hex_00.hex_6f.Def_dusart_mesh_upper_group358_part03
import Definitions.hex_39.hex_f8.Def_dusart_mesh_upper_group358_part04
import Definitions.hex_50.hex_c1.Def_dusart_mesh_upper_group358_part05
import Definitions.hex_11.hex_eb.Def_dusart_mesh_upper_group358_part06
import Definitions.hex_fa.hex_a9.Def_dusart_mesh_upper_group358_part07
import Definitions.hex_3e.hex_73.Def_dusart_mesh_upper_group358_part08
import Definitions.hex_1c.hex_06.Def_dusart_mesh_upper_group358_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g358 : DusartNumeric.GenericSpec 4394967296 4411744512 4394911128012826 4411691625760306 := by
 intro S step compose
 exact (compose (g358_part0 S step @compose) (compose (g358_part1 S step @compose) (compose (g358_part2 S step @compose) (compose (g358_part3 S step @compose) (compose (g358_part4 S step @compose) (compose (g358_part5 S step @compose) (compose (g358_part6 S step @compose) (compose (g358_part7 S step @compose) (compose (g358_part8 S step @compose) (g358_part9 S step @compose))))))))))
end DusartFinitePlain


