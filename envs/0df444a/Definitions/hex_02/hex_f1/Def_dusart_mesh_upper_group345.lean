-- Prove2me | Definitions.hex_02.hex_f1.Def_dusart_mesh_upper_group345
-- name    : dusart_mesh_upper_group345
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:31:45.800619+00:00
-- url     : https://prove2.me/theorems/02f18d9d-3a70-452c-8ed1-d6e273b4a519
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_29.hex_f6.Def_dusart_mesh_upper_group345_part00
import Definitions.hex_f3.hex_4d.Def_dusart_mesh_upper_group345_part01
import Definitions.hex_94.hex_a3.Def_dusart_mesh_upper_group345_part02
import Definitions.hex_52.hex_22.Def_dusart_mesh_upper_group345_part03
import Definitions.hex_7f.hex_de.Def_dusart_mesh_upper_group345_part04
import Definitions.hex_07.hex_a0.Def_dusart_mesh_upper_group345_part05
import Definitions.hex_3d.hex_a9.Def_dusart_mesh_upper_group345_part06
import Definitions.hex_e1.hex_0f.Def_dusart_mesh_upper_group345_part07
import Definitions.hex_d9.hex_e5.Def_dusart_mesh_upper_group345_part08
import Definitions.hex_61.hex_27.Def_dusart_mesh_upper_group345_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g345 : DusartNumeric.GenericSpec 4176863488 4193640704 4176784941689640 4193556514416307 := by
 intro S step compose
 exact (compose (g345_part0 S step @compose) (compose (g345_part1 S step @compose) (compose (g345_part2 S step @compose) (compose (g345_part3 S step @compose) (compose (g345_part4 S step @compose) (compose (g345_part5 S step @compose) (compose (g345_part6 S step @compose) (compose (g345_part7 S step @compose) (compose (g345_part8 S step @compose) (g345_part9 S step @compose))))))))))
end DusartFinitePlain


