-- Prove2me | Definitions.hex_c4.hex_45.Def_dusart_mesh_upper_group279
-- name    : dusart_mesh_upper_group279
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:12:15.056071+00:00
-- url     : https://prove2.me/theorems/c44541fb-1c4c-4896-9391-6eda5ec4ddcb
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_8d.hex_20.Def_dusart_mesh_upper_group279_part00
import Definitions.hex_57.hex_38.Def_dusart_mesh_upper_group279_part01
import Definitions.hex_1e.hex_42.Def_dusart_mesh_upper_group279_part02
import Definitions.hex_ec.hex_48.Def_dusart_mesh_upper_group279_part03
import Definitions.hex_18.hex_32.Def_dusart_mesh_upper_group279_part04
import Definitions.hex_7f.hex_92.Def_dusart_mesh_upper_group279_part05
import Definitions.hex_1c.hex_ea.Def_dusart_mesh_upper_group279_part06
import Definitions.hex_a6.hex_cc.Def_dusart_mesh_upper_group279_part07
import Definitions.hex_ab.hex_b2.Def_dusart_mesh_upper_group279_part08
import Definitions.hex_29.hex_66.Def_dusart_mesh_upper_group279_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g279 : DusartNumeric.GenericSpec 3069567232 3086344448 3069515260158200 3086296994856454 := by
 intro S step compose
 exact (compose (g279_part0 S step @compose) (compose (g279_part1 S step @compose) (compose (g279_part2 S step @compose) (compose (g279_part3 S step @compose) (compose (g279_part4 S step @compose) (compose (g279_part5 S step @compose) (compose (g279_part6 S step @compose) (compose (g279_part7 S step @compose) (compose (g279_part8 S step @compose) (g279_part9 S step @compose))))))))))
end DusartFinitePlain


