-- Prove2me | Definitions.hex_f6.hex_38.Def_dusart_mesh_upper_group503
-- name    : dusart_mesh_upper_group503
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:53:24.282007+00:00
-- url     : https://prove2.me/theorems/f638415c-5337-46b0-94bc-aac75854a729
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_0c.hex_db.Def_dusart_mesh_upper_group503_part00
import Definitions.hex_02.hex_8a.Def_dusart_mesh_upper_group503_part01
import Definitions.hex_86.hex_51.Def_dusart_mesh_upper_group503_part02
import Definitions.hex_4f.hex_11.Def_dusart_mesh_upper_group503_part03
import Definitions.hex_b8.hex_62.Def_dusart_mesh_upper_group503_part04
import Definitions.hex_72.hex_cc.Def_dusart_mesh_upper_group503_part05
import Definitions.hex_f7.hex_dd.Def_dusart_mesh_upper_group503_part06
import Definitions.hex_c1.hex_b4.Def_dusart_mesh_upper_group503_part07
import Definitions.hex_56.hex_62.Def_dusart_mesh_upper_group503_part08
import Definitions.hex_87.hex_dc.Def_dusart_mesh_upper_group503_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g503 : DusartNumeric.GenericSpec 6827663616 6844440832 6827612744967930 6844377176576405 := by
 intro S step compose
 exact (compose (g503_part0 S step @compose) (compose (g503_part1 S step @compose) (compose (g503_part2 S step @compose) (compose (g503_part3 S step @compose) (compose (g503_part4 S step @compose) (compose (g503_part5 S step @compose) (compose (g503_part6 S step @compose) (compose (g503_part7 S step @compose) (compose (g503_part8 S step @compose) (g503_part9 S step @compose))))))))))
end DusartFinitePlain


