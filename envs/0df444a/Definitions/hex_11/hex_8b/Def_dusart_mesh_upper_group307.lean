-- Prove2me | Definitions.hex_11.hex_8b.Def_dusart_mesh_upper_group307
-- name    : dusart_mesh_upper_group307
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:20:33.720424+00:00
-- url     : https://prove2.me/theorems/118b5320-bd2c-4a3d-9abc-c399a71bc0cd
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_38.hex_53.Def_dusart_mesh_upper_group307_part00
import Definitions.hex_d0.hex_b7.Def_dusart_mesh_upper_group307_part01
import Definitions.hex_e0.hex_12.Def_dusart_mesh_upper_group307_part02
import Definitions.hex_8c.hex_b9.Def_dusart_mesh_upper_group307_part03
import Definitions.hex_36.hex_ad.Def_dusart_mesh_upper_group307_part04
import Definitions.hex_c8.hex_08.Def_dusart_mesh_upper_group307_part05
import Definitions.hex_b0.hex_cd.Def_dusart_mesh_upper_group307_part06
import Definitions.hex_8b.hex_9a.Def_dusart_mesh_upper_group307_part07
import Definitions.hex_10.hex_54.Def_dusart_mesh_upper_group307_part08
import Definitions.hex_03.hex_01.Def_dusart_mesh_upper_group307_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g307 : DusartNumeric.GenericSpec 3539329280 3556106496 3539281598249819 3556063170995145 := by
 intro S step compose
 exact (compose (g307_part0 S step @compose) (compose (g307_part1 S step @compose) (compose (g307_part2 S step @compose) (compose (g307_part3 S step @compose) (compose (g307_part4 S step @compose) (compose (g307_part5 S step @compose) (compose (g307_part6 S step @compose) (compose (g307_part7 S step @compose) (compose (g307_part8 S step @compose) (g307_part9 S step @compose))))))))))
end DusartFinitePlain


