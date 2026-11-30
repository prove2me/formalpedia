-- Prove2me | Definitions.hex_1f.hex_a4.Def_dusart_mesh_upper_group333
-- name    : dusart_mesh_upper_group333
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:30:14.441722+00:00
-- url     : https://prove2.me/theorems/1fa4a421-7f41-4504-a2ad-11b9fe66e68d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_f2.hex_2d.Def_dusart_mesh_upper_group333_part00
import Definitions.hex_20.hex_81.Def_dusart_mesh_upper_group333_part01
import Definitions.hex_83.hex_00.Def_dusart_mesh_upper_group333_part02
import Definitions.hex_38.hex_c4.Def_dusart_mesh_upper_group333_part03
import Definitions.hex_02.hex_93.Def_dusart_mesh_upper_group333_part04
import Definitions.hex_1a.hex_b9.Def_dusart_mesh_upper_group333_part05
import Definitions.hex_e4.hex_b2.Def_dusart_mesh_upper_group333_part06
import Definitions.hex_dd.hex_4a.Def_dusart_mesh_upper_group333_part07
import Definitions.hex_67.hex_67.Def_dusart_mesh_upper_group333_part08
import Definitions.hex_8b.hex_03.Def_dusart_mesh_upper_group333_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g333 : DusartNumeric.GenericSpec 3975536896 3992314112 3975497088099443 3992262620822063 := by
 intro S step compose
 exact (compose (g333_part0 S step @compose) (compose (g333_part1 S step @compose) (compose (g333_part2 S step @compose) (compose (g333_part3 S step @compose) (compose (g333_part4 S step @compose) (compose (g333_part5 S step @compose) (compose (g333_part6 S step @compose) (compose (g333_part7 S step @compose) (compose (g333_part8 S step @compose) (g333_part9 S step @compose))))))))))
end DusartFinitePlain


