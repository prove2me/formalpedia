-- Prove2me | Definitions.hex_31.hex_d6.Def_dusart_mesh_upper_group448
-- name    : dusart_mesh_upper_group448
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:48:34.503953+00:00
-- url     : https://prove2.me/theorems/31d64a21-76dd-4698-a56b-f6349d91b905
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d0.hex_7f.Def_dusart_mesh_upper_group448_part00
import Definitions.hex_d6.hex_2e.Def_dusart_mesh_upper_group448_part01
import Definitions.hex_28.hex_02.Def_dusart_mesh_upper_group448_part02
import Definitions.hex_f0.hex_b8.Def_dusart_mesh_upper_group448_part03
import Definitions.hex_be.hex_0f.Def_dusart_mesh_upper_group448_part04
import Definitions.hex_bd.hex_d0.Def_dusart_mesh_upper_group448_part05
import Definitions.hex_c9.hex_df.Def_dusart_mesh_upper_group448_part06
import Definitions.hex_75.hex_bf.Def_dusart_mesh_upper_group448_part07
import Definitions.hex_3e.hex_37.Def_dusart_mesh_upper_group448_part08
import Definitions.hex_1e.hex_ab.Def_dusart_mesh_upper_group448_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g448 : DusartNumeric.GenericSpec 5904916736 5921693952 5904842320605741 5921613235285986 := by
 intro S step compose
 exact (compose (g448_part0 S step @compose) (compose (g448_part1 S step @compose) (compose (g448_part2 S step @compose) (compose (g448_part3 S step @compose) (compose (g448_part4 S step @compose) (compose (g448_part5 S step @compose) (compose (g448_part6 S step @compose) (compose (g448_part7 S step @compose) (compose (g448_part8 S step @compose) (g448_part9 S step @compose))))))))))
end DusartFinitePlain


