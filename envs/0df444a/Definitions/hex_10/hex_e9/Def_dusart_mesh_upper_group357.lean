-- Prove2me | Definitions.hex_10.hex_e9.Def_dusart_mesh_upper_group357
-- name    : dusart_mesh_upper_group357
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:33:19.743886+00:00
-- url     : https://prove2.me/theorems/10e952db-df0b-4b0f-8601-9efb3bff80bb
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_75.hex_30.Def_dusart_mesh_upper_group357_part00
import Definitions.hex_dc.hex_71.Def_dusart_mesh_upper_group357_part01
import Definitions.hex_01.hex_4d.Def_dusart_mesh_upper_group357_part02
import Definitions.hex_c9.hex_6a.Def_dusart_mesh_upper_group357_part03
import Definitions.hex_73.hex_b4.Def_dusart_mesh_upper_group357_part04
import Definitions.hex_79.hex_d4.Def_dusart_mesh_upper_group357_part05
import Definitions.hex_f0.hex_16.Def_dusart_mesh_upper_group357_part06
import Definitions.hex_2b.hex_47.Def_dusart_mesh_upper_group357_part07
import Definitions.hex_dd.hex_20.Def_dusart_mesh_upper_group357_part08
import Definitions.hex_b4.hex_2d.Def_dusart_mesh_upper_group357_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g357 : DusartNumeric.GenericSpec 4378190080 4394967296 4378143440479471 4394911128012826 := by
 intro S step compose
 exact (compose (g357_part0 S step @compose) (compose (g357_part1 S step @compose) (compose (g357_part2 S step @compose) (compose (g357_part3 S step @compose) (compose (g357_part4 S step @compose) (compose (g357_part5 S step @compose) (compose (g357_part6 S step @compose) (compose (g357_part7 S step @compose) (compose (g357_part8 S step @compose) (g357_part9 S step @compose))))))))))
end DusartFinitePlain


