-- Prove2me | Definitions.hex_11.hex_0d.Def_dusart_mesh_upper_group391
-- name    : dusart_mesh_upper_group391
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:38:22.221236+00:00
-- url     : https://prove2.me/theorems/110d9569-3def-4aff-9527-c192774b72a4
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_82.hex_3a.Def_dusart_mesh_upper_group391_part00
import Definitions.hex_f1.hex_d9.Def_dusart_mesh_upper_group391_part01
import Definitions.hex_55.hex_7a.Def_dusart_mesh_upper_group391_part02
import Definitions.hex_7c.hex_82.Def_dusart_mesh_upper_group391_part03
import Definitions.hex_43.hex_60.Def_dusart_mesh_upper_group391_part04
import Definitions.hex_f5.hex_3c.Def_dusart_mesh_upper_group391_part05
import Definitions.hex_33.hex_ff.Def_dusart_mesh_upper_group391_part06
import Definitions.hex_84.hex_8c.Def_dusart_mesh_upper_group391_part07
import Definitions.hex_26.hex_dc.Def_dusart_mesh_upper_group391_part08
import Definitions.hex_2e.hex_2f.Def_dusart_mesh_upper_group391_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g391 : DusartNumeric.GenericSpec 4948615424 4965392640 4948544727062222 4965331966797897 := by
 intro S step compose
 exact (compose (g391_part0 S step @compose) (compose (g391_part1 S step @compose) (compose (g391_part2 S step @compose) (compose (g391_part3 S step @compose) (compose (g391_part4 S step @compose) (compose (g391_part5 S step @compose) (compose (g391_part6 S step @compose) (compose (g391_part7 S step @compose) (compose (g391_part8 S step @compose) (g391_part9 S step @compose))))))))))
end DusartFinitePlain


