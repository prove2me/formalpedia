-- Prove2me | Definitions.hex_20.hex_b8.Def_dusart_mesh_upper_group162
-- name    : dusart_mesh_upper_group162
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:58:25.828992+00:00
-- url     : https://prove2.me/theorems/20b89524-21db-4741-af7f-c492f0ae5fb8
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_a9.hex_5e.Def_dusart_mesh_upper_group162_part00
import Definitions.hex_6b.hex_d0.Def_dusart_mesh_upper_group162_part01
import Definitions.hex_a4.hex_04.Def_dusart_mesh_upper_group162_part02
import Definitions.hex_ea.hex_f8.Def_dusart_mesh_upper_group162_part03
import Definitions.hex_86.hex_d1.Def_dusart_mesh_upper_group162_part04
import Definitions.hex_b2.hex_6a.Def_dusart_mesh_upper_group162_part05
import Definitions.hex_2d.hex_a5.Def_dusart_mesh_upper_group162_part06
import Definitions.hex_5f.hex_70.Def_dusart_mesh_upper_group162_part07
import Definitions.hex_d1.hex_e2.Def_dusart_mesh_upper_group162_part08
import Definitions.hex_bb.hex_97.Def_dusart_mesh_upper_group162_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g162 : DusartNumeric.GenericSpec 1106632960 1123410176 1106617548045393 1123398274708753 := by
 intro S step compose
 exact (compose (g162_part0 S step @compose) (compose (g162_part1 S step @compose) (compose (g162_part2 S step @compose) (compose (g162_part3 S step @compose) (compose (g162_part4 S step @compose) (compose (g162_part5 S step @compose) (compose (g162_part6 S step @compose) (compose (g162_part7 S step @compose) (compose (g162_part8 S step @compose) (g162_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g162


