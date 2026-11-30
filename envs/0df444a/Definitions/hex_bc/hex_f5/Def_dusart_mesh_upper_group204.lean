-- Prove2me | Definitions.hex_bc.hex_f5.Def_dusart_mesh_upper_group204
-- name    : dusart_mesh_upper_group204
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:02:08.678272+00:00
-- url     : https://prove2.me/theorems/bcf527c7-a273-41ff-954d-d61c05fd130d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b6.hex_d9.Def_dusart_mesh_upper_group204_part00
import Definitions.hex_44.hex_a4.Def_dusart_mesh_upper_group204_part01
import Definitions.hex_96.hex_d1.Def_dusart_mesh_upper_group204_part02
import Definitions.hex_1a.hex_31.Def_dusart_mesh_upper_group204_part03
import Definitions.hex_3c.hex_e2.Def_dusart_mesh_upper_group204_part04
import Definitions.hex_ae.hex_da.Def_dusart_mesh_upper_group204_part05
import Definitions.hex_62.hex_7f.Def_dusart_mesh_upper_group204_part06
import Definitions.hex_80.hex_7e.Def_dusart_mesh_upper_group204_part07
import Definitions.hex_79.hex_36.Def_dusart_mesh_upper_group204_part08
import Definitions.hex_97.hex_b8.Def_dusart_mesh_upper_group204_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g204 : DusartNumeric.GenericSpec 1811276032 1828053248 1811247136805645 1828018271155455 := by
 intro S step compose
 exact (compose (g204_part0 S step @compose) (compose (g204_part1 S step @compose) (compose (g204_part2 S step @compose) (compose (g204_part3 S step @compose) (compose (g204_part4 S step @compose) (compose (g204_part5 S step @compose) (compose (g204_part6 S step @compose) (compose (g204_part7 S step @compose) (compose (g204_part8 S step @compose) (g204_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g204


