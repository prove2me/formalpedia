-- Prove2me | Definitions.hex_a3.hex_83.Def_dusart_mesh_upper_group213
-- name    : dusart_mesh_upper_group213
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:02:47.854262+00:00
-- url     : https://prove2.me/theorems/a38389c7-6076-4822-a7e7-deb7c2f56caf
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_8f.hex_26.Def_dusart_mesh_upper_group213_part00
import Definitions.hex_dc.hex_c0.Def_dusart_mesh_upper_group213_part01
import Definitions.hex_c1.hex_f6.Def_dusart_mesh_upper_group213_part02
import Definitions.hex_5f.hex_6b.Def_dusart_mesh_upper_group213_part03
import Definitions.hex_ff.hex_44.Def_dusart_mesh_upper_group213_part04
import Definitions.hex_ce.hex_d1.Def_dusart_mesh_upper_group213_part05
import Definitions.hex_95.hex_4d.Def_dusart_mesh_upper_group213_part06
import Definitions.hex_2e.hex_a2.Def_dusart_mesh_upper_group213_part07
import Definitions.hex_18.hex_8c.Def_dusart_mesh_upper_group213_part08
import Definitions.hex_32.hex_8a.Def_dusart_mesh_upper_group213_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g213 : DusartNumeric.GenericSpec 1962270976 1979048192 1962220981220282 1979001356112509 := by
 intro S step compose
 exact (compose (g213_part0 S step @compose) (compose (g213_part1 S step @compose) (compose (g213_part2 S step @compose) (compose (g213_part3 S step @compose) (compose (g213_part4 S step @compose) (compose (g213_part5 S step @compose) (compose (g213_part6 S step @compose) (compose (g213_part7 S step @compose) (compose (g213_part8 S step @compose) (g213_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g213


