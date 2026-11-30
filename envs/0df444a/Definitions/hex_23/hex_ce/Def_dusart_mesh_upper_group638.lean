-- Prove2me | Definitions.hex_23.hex_ce.Def_dusart_mesh_upper_group638
-- name    : dusart_mesh_upper_group638
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:05:31.380988+00:00
-- url     : https://prove2.me/theorems/23cef732-0db4-436a-865e-f6e8e00a13c0
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_da.hex_a0.Def_dusart_mesh_upper_group638_part00
import Definitions.hex_26.hex_d3.Def_dusart_mesh_upper_group638_part01
import Definitions.hex_0f.hex_93.Def_dusart_mesh_upper_group638_part02
import Definitions.hex_f4.hex_11.Def_dusart_mesh_upper_group638_part03
import Definitions.hex_a2.hex_25.Def_dusart_mesh_upper_group638_part04
import Definitions.hex_f4.hex_9f.Def_dusart_mesh_upper_group638_part05
import Definitions.hex_88.hex_a4.Def_dusart_mesh_upper_group638_part06
import Definitions.hex_79.hex_31.Def_dusart_mesh_upper_group638_part07
import Definitions.hex_86.hex_7a.Def_dusart_mesh_upper_group638_part08
import Definitions.hex_4a.hex_d7.Def_dusart_mesh_upper_group638_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g638 : DusartNumeric.GenericSpec 9092587776 9109364992 9092501640137034 9109271493254758 := by
 intro S step compose
 exact (compose (g638_part0 S step @compose) (compose (g638_part1 S step @compose) (compose (g638_part2 S step @compose) (compose (g638_part3 S step @compose) (compose (g638_part4 S step @compose) (compose (g638_part5 S step @compose) (compose (g638_part6 S step @compose) (compose (g638_part7 S step @compose) (compose (g638_part8 S step @compose) (g638_part9 S step @compose))))))))))
end DusartFinitePlain


