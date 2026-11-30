-- Prove2me | Definitions.hex_93.hex_5e.Def_dusart_mesh_upper_group290
-- name    : dusart_mesh_upper_group290
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:14:26.842222+00:00
-- url     : https://prove2.me/theorems/935eb963-568e-4af8-a76b-d5e922556aa6
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_40.hex_6b.Def_dusart_mesh_upper_group290_part00
import Definitions.hex_64.hex_00.Def_dusart_mesh_upper_group290_part01
import Definitions.hex_71.hex_11.Def_dusart_mesh_upper_group290_part02
import Definitions.hex_7a.hex_81.Def_dusart_mesh_upper_group290_part03
import Definitions.hex_08.hex_6b.Def_dusart_mesh_upper_group290_part04
import Definitions.hex_19.hex_7d.Def_dusart_mesh_upper_group290_part05
import Definitions.hex_50.hex_07.Def_dusart_mesh_upper_group290_part06
import Definitions.hex_f8.hex_7d.Def_dusart_mesh_upper_group290_part07
import Definitions.hex_07.hex_1e.Def_dusart_mesh_upper_group290_part08
import Definitions.hex_b8.hex_11.Def_dusart_mesh_upper_group290_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g290 : DusartNumeric.GenericSpec 3254116608 3270893824 3254055688436412 3270819937394238 := by
 intro S step compose
 exact (compose (g290_part0 S step @compose) (compose (g290_part1 S step @compose) (compose (g290_part2 S step @compose) (compose (g290_part3 S step @compose) (compose (g290_part4 S step @compose) (compose (g290_part5 S step @compose) (compose (g290_part6 S step @compose) (compose (g290_part7 S step @compose) (compose (g290_part8 S step @compose) (g290_part9 S step @compose))))))))))
end DusartFinitePlain


