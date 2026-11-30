-- Prove2me | Definitions.hex_1c.hex_a4.Def_dusart_mesh_upper_group635
-- name    : dusart_mesh_upper_group635
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:05:01.970002+00:00
-- url     : https://prove2.me/theorems/1ca42f45-1231-47d5-875b-fae5c17c843a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c9.hex_a0.Def_dusart_mesh_upper_group635_part00
import Definitions.hex_e6.hex_29.Def_dusart_mesh_upper_group635_part01
import Definitions.hex_0f.hex_2b.Def_dusart_mesh_upper_group635_part02
import Definitions.hex_c9.hex_55.Def_dusart_mesh_upper_group635_part03
import Definitions.hex_78.hex_57.Def_dusart_mesh_upper_group635_part04
import Definitions.hex_9a.hex_8d.Def_dusart_mesh_upper_group635_part05
import Definitions.hex_53.hex_61.Def_dusart_mesh_upper_group635_part06
import Definitions.hex_e0.hex_ef.Def_dusart_mesh_upper_group635_part07
import Definitions.hex_f8.hex_36.Def_dusart_mesh_upper_group635_part08
import Definitions.hex_0e.hex_3e.Def_dusart_mesh_upper_group635_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g635 : DusartNumeric.GenericSpec 9042256128 9059033344 9042169324373999 9058946172797222 := by
 intro S step compose
 exact (compose (g635_part0 S step @compose) (compose (g635_part1 S step @compose) (compose (g635_part2 S step @compose) (compose (g635_part3 S step @compose) (compose (g635_part4 S step @compose) (compose (g635_part5 S step @compose) (compose (g635_part6 S step @compose) (compose (g635_part7 S step @compose) (compose (g635_part8 S step @compose) (g635_part9 S step @compose))))))))))
end DusartFinitePlain


