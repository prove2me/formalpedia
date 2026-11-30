-- Prove2me | Definitions.hex_c4.hex_06.Def_dusart_mesh_upper_group654
-- name    : dusart_mesh_upper_group654
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:10:28.007983+00:00
-- url     : https://prove2.me/theorems/c406b79f-92f9-4463-872f-bc2da8b59da3
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_fa.hex_2c.Def_dusart_mesh_upper_group654_part00
import Definitions.hex_66.hex_46.Def_dusart_mesh_upper_group654_part01
import Definitions.hex_2e.hex_65.Def_dusart_mesh_upper_group654_part02
import Definitions.hex_13.hex_9d.Def_dusart_mesh_upper_group654_part03
import Definitions.hex_9d.hex_87.Def_dusart_mesh_upper_group654_part04
import Definitions.hex_f0.hex_d9.Def_dusart_mesh_upper_group654_part05
import Definitions.hex_93.hex_67.Def_dusart_mesh_upper_group654_part06
import Definitions.hex_ea.hex_6c.Def_dusart_mesh_upper_group654_part07
import Definitions.hex_2a.hex_13.Def_dusart_mesh_upper_group654_part08
import Definitions.hex_24.hex_b3.Def_dusart_mesh_upper_group654_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g654 : DusartNumeric.GenericSpec 9361023232 9377800448 9360932758300406 9377698979977643 := by
 intro S step compose
 exact (compose (g654_part0 S step @compose) (compose (g654_part1 S step @compose) (compose (g654_part2 S step @compose) (compose (g654_part3 S step @compose) (compose (g654_part4 S step @compose) (compose (g654_part5 S step @compose) (compose (g654_part6 S step @compose) (compose (g654_part7 S step @compose) (compose (g654_part8 S step @compose) (g654_part9 S step @compose))))))))))
end DusartFinitePlain


