-- Prove2me | Definitions.hex_17.hex_aa.Def_dusart_mesh_upper_group172
-- name    : dusart_mesh_upper_group172
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:57:28.069763+00:00
-- url     : https://prove2.me/theorems/17aad689-59d1-49fd-9d03-a554b1c3c77e
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_35.hex_89.Def_dusart_mesh_upper_group172_part00
import Definitions.hex_f3.hex_85.Def_dusart_mesh_upper_group172_part01
import Definitions.hex_7a.hex_0a.Def_dusart_mesh_upper_group172_part02
import Definitions.hex_d7.hex_5f.Def_dusart_mesh_upper_group172_part03
import Definitions.hex_19.hex_8b.Def_dusart_mesh_upper_group172_part04
import Definitions.hex_94.hex_45.Def_dusart_mesh_upper_group172_part05
import Definitions.hex_09.hex_1d.Def_dusart_mesh_upper_group172_part06
import Definitions.hex_39.hex_34.Def_dusart_mesh_upper_group172_part07
import Definitions.hex_6a.hex_6b.Def_dusart_mesh_upper_group172_part08
import Definitions.hex_a2.hex_d6.Def_dusart_mesh_upper_group172_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g172 : DusartNumeric.GenericSpec 1274405120 1291182336 1274372700489038 1291149351573464 := by
 intro S step compose
 exact (compose (g172_part0 S step @compose) (compose (g172_part1 S step @compose) (compose (g172_part2 S step @compose) (compose (g172_part3 S step @compose) (compose (g172_part4 S step @compose) (compose (g172_part5 S step @compose) (compose (g172_part6 S step @compose) (compose (g172_part7 S step @compose) (compose (g172_part8 S step @compose) (g172_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g172


