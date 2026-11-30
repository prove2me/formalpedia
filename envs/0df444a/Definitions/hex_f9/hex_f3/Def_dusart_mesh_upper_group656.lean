-- Prove2me | Definitions.hex_f9.hex_f3.Def_dusart_mesh_upper_group656
-- name    : dusart_mesh_upper_group656
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:10:40.18462+00:00
-- url     : https://prove2.me/theorems/f9f3b146-fb27-4212-9639-1cabc09d209b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_9c.hex_72.Def_dusart_mesh_upper_group656_part00
import Definitions.hex_02.hex_0f.Def_dusart_mesh_upper_group656_part01
import Definitions.hex_36.hex_c5.Def_dusart_mesh_upper_group656_part02
import Definitions.hex_67.hex_8c.Def_dusart_mesh_upper_group656_part03
import Definitions.hex_ae.hex_f9.Def_dusart_mesh_upper_group656_part04
import Definitions.hex_b0.hex_7b.Def_dusart_mesh_upper_group656_part05
import Definitions.hex_46.hex_cc.Def_dusart_mesh_upper_group656_part06
import Definitions.hex_1b.hex_32.Def_dusart_mesh_upper_group656_part07
import Definitions.hex_f4.hex_f0.Def_dusart_mesh_upper_group656_part08
import Definitions.hex_4d.hex_48.Def_dusart_mesh_upper_group656_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g656 : DusartNumeric.GenericSpec 9394577664 9411354880 9394490159695874 9411264939493626 := by
 intro S step compose
 exact (compose (g656_part0 S step @compose) (compose (g656_part1 S step @compose) (compose (g656_part2 S step @compose) (compose (g656_part3 S step @compose) (compose (g656_part4 S step @compose) (compose (g656_part5 S step @compose) (compose (g656_part6 S step @compose) (compose (g656_part7 S step @compose) (compose (g656_part8 S step @compose) (g656_part9 S step @compose))))))))))
end DusartFinitePlain


