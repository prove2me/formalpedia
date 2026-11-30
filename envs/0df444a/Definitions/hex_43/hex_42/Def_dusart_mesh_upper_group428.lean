-- Prove2me | Definitions.hex_43.hex_42.Def_dusart_mesh_upper_group428
-- name    : dusart_mesh_upper_group428
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:44:03.916704+00:00
-- url     : https://prove2.me/theorems/4342502f-21f3-4710-8a67-5ffdc7a74aa5
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ef.hex_20.Def_dusart_mesh_upper_group428_part00
import Definitions.hex_82.hex_3f.Def_dusart_mesh_upper_group428_part01
import Definitions.hex_72.hex_66.Def_dusart_mesh_upper_group428_part02
import Definitions.hex_72.hex_f2.Def_dusart_mesh_upper_group428_part03
import Definitions.hex_58.hex_18.Def_dusart_mesh_upper_group428_part04
import Definitions.hex_16.hex_5c.Def_dusart_mesh_upper_group428_part05
import Definitions.hex_72.hex_4a.Def_dusart_mesh_upper_group428_part06
import Definitions.hex_6e.hex_aa.Def_dusart_mesh_upper_group428_part07
import Definitions.hex_19.hex_78.Def_dusart_mesh_upper_group428_part08
import Definitions.hex_63.hex_5f.Def_dusart_mesh_upper_group428_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g428 : DusartNumeric.GenericSpec 5569372416 5586149632 5569281288368260 5586073789076650 := by
 intro S step compose
 exact (compose (g428_part0 S step @compose) (compose (g428_part1 S step @compose) (compose (g428_part2 S step @compose) (compose (g428_part3 S step @compose) (compose (g428_part4 S step @compose) (compose (g428_part5 S step @compose) (compose (g428_part6 S step @compose) (compose (g428_part7 S step @compose) (compose (g428_part8 S step @compose) (g428_part9 S step @compose))))))))))
end DusartFinitePlain


