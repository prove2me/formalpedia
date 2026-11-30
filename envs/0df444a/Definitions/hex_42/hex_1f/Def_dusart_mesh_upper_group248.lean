-- Prove2me | Definitions.hex_42.hex_1f.Def_dusart_mesh_upper_group248
-- name    : dusart_mesh_upper_group248
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:03:24.721838+00:00
-- url     : https://prove2.me/theorems/421f7fc4-92e1-4d0a-958c-d6cf5aa3d72b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_8e.hex_71.Def_dusart_mesh_upper_group248_part00
import Definitions.hex_e1.hex_db.Def_dusart_mesh_upper_group248_part01
import Definitions.hex_53.hex_db.Def_dusart_mesh_upper_group248_part02
import Definitions.hex_32.hex_5d.Def_dusart_mesh_upper_group248_part03
import Definitions.hex_33.hex_6d.Def_dusart_mesh_upper_group248_part04
import Definitions.hex_fc.hex_13.Def_dusart_mesh_upper_group248_part05
import Definitions.hex_65.hex_7f.Def_dusart_mesh_upper_group248_part06
import Definitions.hex_ba.hex_c1.Def_dusart_mesh_upper_group248_part07
import Definitions.hex_29.hex_cb.Def_dusart_mesh_upper_group248_part08
import Definitions.hex_8e.hex_bb.Def_dusart_mesh_upper_group248_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g248 : DusartNumeric.GenericSpec 2549473536 2566250752 2549432723749195 2566221691199887 := by
 intro S step compose
 exact (compose (g248_part0 S step @compose) (compose (g248_part1 S step @compose) (compose (g248_part2 S step @compose) (compose (g248_part3 S step @compose) (compose (g248_part4 S step @compose) (compose (g248_part5 S step @compose) (compose (g248_part6 S step @compose) (compose (g248_part7 S step @compose) (compose (g248_part8 S step @compose) (g248_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g248


