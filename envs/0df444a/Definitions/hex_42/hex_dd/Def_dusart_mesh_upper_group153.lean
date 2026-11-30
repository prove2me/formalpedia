-- Prove2me | Definitions.hex_42.hex_dd.Def_dusart_mesh_upper_group153
-- name    : dusart_mesh_upper_group153
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:56:20.396+00:00
-- url     : https://prove2.me/theorems/42ddd940-5b7a-4465-be84-158cb3aae798
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_57.hex_09.Def_dusart_mesh_upper_group153_part00
import Definitions.hex_db.hex_8d.Def_dusart_mesh_upper_group153_part01
import Definitions.hex_cd.hex_3d.Def_dusart_mesh_upper_group153_part02
import Definitions.hex_ef.hex_8d.Def_dusart_mesh_upper_group153_part03
import Definitions.hex_7c.hex_8f.Def_dusart_mesh_upper_group153_part04
import Definitions.hex_86.hex_bd.Def_dusart_mesh_upper_group153_part05
import Definitions.hex_f8.hex_55.Def_dusart_mesh_upper_group153_part06
import Definitions.hex_81.hex_c9.Def_dusart_mesh_upper_group153_part07
import Definitions.hex_e4.hex_a3.Def_dusart_mesh_upper_group153_part08
import Definitions.hex_8a.hex_26.Def_dusart_mesh_upper_group153_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g153 : DusartNumeric.GenericSpec 955638016 972415232 955604281400543 972387840501709 := by
 intro S step compose
 exact (compose (g153_part0 S step @compose) (compose (g153_part1 S step @compose) (compose (g153_part2 S step @compose) (compose (g153_part3 S step @compose) (compose (g153_part4 S step @compose) (compose (g153_part5 S step @compose) (compose (g153_part6 S step @compose) (compose (g153_part7 S step @compose) (compose (g153_part8 S step @compose) (g153_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g153


