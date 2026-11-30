-- Prove2me | Definitions.hex_00.hex_1b.Def_dusart_mesh_upper_group683
-- name    : dusart_mesh_upper_group683
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:18:36.017983+00:00
-- url     : https://prove2.me/theorems/001b1a49-0daa-4b58-b7ca-7fe926988b36
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_21.hex_7c.Def_dusart_mesh_upper_group683_part00
import Definitions.hex_b1.hex_ff.Def_dusart_mesh_upper_group683_part01
import Definitions.hex_e0.hex_ae.Def_dusart_mesh_upper_group683_part02
import Definitions.hex_a5.hex_1b.Def_dusart_mesh_upper_group683_part03
import Definitions.hex_77.hex_93.Def_dusart_mesh_upper_group683_part04
import Definitions.hex_77.hex_e1.Def_dusart_mesh_upper_group683_part05
import Definitions.hex_d5.hex_10.Def_dusart_mesh_upper_group683_part06
import Definitions.hex_fa.hex_3d.Def_dusart_mesh_upper_group683_part07
import Definitions.hex_d0.hex_d2.Def_dusart_mesh_upper_group683_part08
import Definitions.hex_99.hex_57.Def_dusart_mesh_upper_group683_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g683 : DusartNumeric.GenericSpec 9847562496 9864339712 9847508176138270 9864286328256780 := by
 intro S step compose
 exact (compose (g683_part0 S step @compose) (compose (g683_part1 S step @compose) (compose (g683_part2 S step @compose) (compose (g683_part3 S step @compose) (compose (g683_part4 S step @compose) (compose (g683_part5 S step @compose) (compose (g683_part6 S step @compose) (compose (g683_part7 S step @compose) (compose (g683_part8 S step @compose) (g683_part9 S step @compose))))))))))
end DusartFinitePlain


