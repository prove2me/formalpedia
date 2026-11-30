-- Prove2me | Definitions.hex_e2.hex_61.Def_dusart_mesh_upper_group321
-- name    : dusart_mesh_upper_group321
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:24:55.000238+00:00
-- url     : https://prove2.me/theorems/e261f0a7-1333-44b0-8bff-f4e32d463c3a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_3d.hex_eb.Def_dusart_mesh_upper_group321_part00
import Definitions.hex_37.hex_ce.Def_dusart_mesh_upper_group321_part01
import Definitions.hex_76.hex_2b.Def_dusart_mesh_upper_group321_part02
import Definitions.hex_76.hex_3d.Def_dusart_mesh_upper_group321_part03
import Definitions.hex_c5.hex_00.Def_dusart_mesh_upper_group321_part04
import Definitions.hex_c1.hex_39.Def_dusart_mesh_upper_group321_part05
import Definitions.hex_97.hex_80.Def_dusart_mesh_upper_group321_part06
import Definitions.hex_36.hex_b0.Def_dusart_mesh_upper_group321_part07
import Definitions.hex_34.hex_f8.Def_dusart_mesh_upper_group321_part08
import Definitions.hex_9e.hex_c4.Def_dusart_mesh_upper_group321_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g321 : DusartNumeric.GenericSpec 3774210304 3790987520 3774185101143134 3790956007525928 := by
 intro S step compose
 exact (compose (g321_part0 S step @compose) (compose (g321_part1 S step @compose) (compose (g321_part2 S step @compose) (compose (g321_part3 S step @compose) (compose (g321_part4 S step @compose) (compose (g321_part5 S step @compose) (compose (g321_part6 S step @compose) (compose (g321_part7 S step @compose) (compose (g321_part8 S step @compose) (g321_part9 S step @compose))))))))))
end DusartFinitePlain


