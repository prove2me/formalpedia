-- Prove2me | Definitions.hex_ba.hex_a4.Def_dusart_mesh_upper_group658
-- name    : dusart_mesh_upper_group658
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:10:26.359296+00:00
-- url     : https://prove2.me/theorems/baa4a00c-f184-42ec-b097-1661d2bab342
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_1e.hex_2d.Def_dusart_mesh_upper_group658_part00
import Definitions.hex_5a.hex_43.Def_dusart_mesh_upper_group658_part01
import Definitions.hex_29.hex_6f.Def_dusart_mesh_upper_group658_part02
import Definitions.hex_3e.hex_57.Def_dusart_mesh_upper_group658_part03
import Definitions.hex_80.hex_ba.Def_dusart_mesh_upper_group658_part04
import Definitions.hex_33.hex_22.Def_dusart_mesh_upper_group658_part05
import Definitions.hex_00.hex_7e.Def_dusart_mesh_upper_group658_part06
import Definitions.hex_21.hex_81.Def_dusart_mesh_upper_group658_part07
import Definitions.hex_d4.hex_b7.Def_dusart_mesh_upper_group658_part08
import Definitions.hex_6f.hex_9d.Def_dusart_mesh_upper_group658_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g658 : DusartNumeric.GenericSpec 9428132096 9444909312 9428053009794339 9444831448491728 := by
 intro S step compose
 exact (compose (g658_part0 S step @compose) (compose (g658_part1 S step @compose) (compose (g658_part2 S step @compose) (compose (g658_part3 S step @compose) (compose (g658_part4 S step @compose) (compose (g658_part5 S step @compose) (compose (g658_part6 S step @compose) (compose (g658_part7 S step @compose) (compose (g658_part8 S step @compose) (g658_part9 S step @compose))))))))))
end DusartFinitePlain


