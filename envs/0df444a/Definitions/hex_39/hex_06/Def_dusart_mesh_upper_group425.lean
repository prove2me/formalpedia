-- Prove2me | Definitions.hex_39.hex_06.Def_dusart_mesh_upper_group425
-- name    : dusart_mesh_upper_group425
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:44:02.101002+00:00
-- url     : https://prove2.me/theorems/3906ef2a-3550-4f8d-bdd3-26a9dbdb4bdf
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_71.hex_2e.Def_dusart_mesh_upper_group425_part00
import Definitions.hex_b7.hex_c1.Def_dusart_mesh_upper_group425_part01
import Definitions.hex_97.hex_d6.Def_dusart_mesh_upper_group425_part02
import Definitions.hex_3e.hex_d6.Def_dusart_mesh_upper_group425_part03
import Definitions.hex_ab.hex_5b.Def_dusart_mesh_upper_group425_part04
import Definitions.hex_62.hex_f8.Def_dusart_mesh_upper_group425_part05
import Definitions.hex_e1.hex_e6.Def_dusart_mesh_upper_group425_part06
import Definitions.hex_a4.hex_90.Def_dusart_mesh_upper_group425_part07
import Definitions.hex_11.hex_be.Def_dusart_mesh_upper_group425_part08
import Definitions.hex_96.hex_7c.Def_dusart_mesh_upper_group425_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g425 : DusartNumeric.GenericSpec 5519040768 5535817984 5518951462684406 5535714680119989 := by
 intro S step compose
 exact (compose (g425_part0 S step @compose) (compose (g425_part1 S step @compose) (compose (g425_part2 S step @compose) (compose (g425_part3 S step @compose) (compose (g425_part4 S step @compose) (compose (g425_part5 S step @compose) (compose (g425_part6 S step @compose) (compose (g425_part7 S step @compose) (compose (g425_part8 S step @compose) (g425_part9 S step @compose))))))))))
end DusartFinitePlain


