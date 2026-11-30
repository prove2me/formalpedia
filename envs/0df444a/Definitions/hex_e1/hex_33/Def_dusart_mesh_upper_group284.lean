-- Prove2me | Definitions.hex_e1.hex_33.Def_dusart_mesh_upper_group284
-- name    : dusart_mesh_upper_group284
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:13:58.489183+00:00
-- url     : https://prove2.me/theorems/e1334959-9339-4838-8ce3-35670e71aa2f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_5a.hex_a6.Def_dusart_mesh_upper_group284_part00
import Definitions.hex_d6.hex_86.Def_dusart_mesh_upper_group284_part01
import Definitions.hex_fc.hex_1b.Def_dusart_mesh_upper_group284_part02
import Definitions.hex_e1.hex_32.Def_dusart_mesh_upper_group284_part03
import Definitions.hex_f6.hex_36.Def_dusart_mesh_upper_group284_part04
import Definitions.hex_ab.hex_ad.Def_dusart_mesh_upper_group284_part05
import Definitions.hex_f2.hex_75.Def_dusart_mesh_upper_group284_part06
import Definitions.hex_46.hex_5a.Def_dusart_mesh_upper_group284_part07
import Definitions.hex_df.hex_de.Def_dusart_mesh_upper_group284_part08
import Definitions.hex_9a.hex_62.Def_dusart_mesh_upper_group284_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g284 : DusartNumeric.GenericSpec 3153453312 3170230528 3153395273775628 3170176269936648 := by
 intro S step compose
 exact (compose (g284_part0 S step @compose) (compose (g284_part1 S step @compose) (compose (g284_part2 S step @compose) (compose (g284_part3 S step @compose) (compose (g284_part4 S step @compose) (compose (g284_part5 S step @compose) (compose (g284_part6 S step @compose) (compose (g284_part7 S step @compose) (compose (g284_part8 S step @compose) (g284_part9 S step @compose))))))))))
end DusartFinitePlain


