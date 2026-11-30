-- Prove2me | Definitions.hex_52.hex_88.Def_dusart_mesh_upper_group558
-- name    : dusart_mesh_upper_group558
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:00:27.112164+00:00
-- url     : https://prove2.me/theorems/5288093c-3a46-4811-8231-85d6b5b01d51
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_fb.hex_ef.Def_dusart_mesh_upper_group558_part00
import Definitions.hex_e8.hex_7c.Def_dusart_mesh_upper_group558_part01
import Definitions.hex_8b.hex_79.Def_dusart_mesh_upper_group558_part02
import Definitions.hex_b6.hex_40.Def_dusart_mesh_upper_group558_part03
import Definitions.hex_74.hex_29.Def_dusart_mesh_upper_group558_part04
import Definitions.hex_1f.hex_4f.Def_dusart_mesh_upper_group558_part05
import Definitions.hex_09.hex_06.Def_dusart_mesh_upper_group558_part06
import Definitions.hex_30.hex_14.Def_dusart_mesh_upper_group558_part07
import Definitions.hex_c1.hex_1d.Def_dusart_mesh_upper_group558_part08
import Definitions.hex_04.hex_47.Def_dusart_mesh_upper_group558_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g558 : DusartNumeric.GenericSpec 7750410496 7767187712 7750273385440170 7767057359357731 := by
 intro S step compose
 exact (compose (g558_part0 S step @compose) (compose (g558_part1 S step @compose) (compose (g558_part2 S step @compose) (compose (g558_part3 S step @compose) (compose (g558_part4 S step @compose) (compose (g558_part5 S step @compose) (compose (g558_part6 S step @compose) (compose (g558_part7 S step @compose) (compose (g558_part8 S step @compose) (g558_part9 S step @compose))))))))))
end DusartFinitePlain


