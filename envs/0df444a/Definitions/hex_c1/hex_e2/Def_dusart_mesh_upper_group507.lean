-- Prove2me | Definitions.hex_c1.hex_e2.Def_dusart_mesh_upper_group507
-- name    : dusart_mesh_upper_group507
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:53:12.492283+00:00
-- url     : https://prove2.me/theorems/c1e24d3f-5f4e-4cbc-a24f-7038c8379a2e
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_04.hex_71.Def_dusart_mesh_upper_group507_part00
import Definitions.hex_4d.hex_3c.Def_dusart_mesh_upper_group507_part01
import Definitions.hex_8f.hex_58.Def_dusart_mesh_upper_group507_part02
import Definitions.hex_4c.hex_a7.Def_dusart_mesh_upper_group507_part03
import Definitions.hex_7e.hex_99.Def_dusart_mesh_upper_group507_part04
import Definitions.hex_bd.hex_77.Def_dusart_mesh_upper_group507_part05
import Definitions.hex_0f.hex_a3.Def_dusart_mesh_upper_group507_part06
import Definitions.hex_2a.hex_c9.Def_dusart_mesh_upper_group507_part07
import Definitions.hex_d4.hex_54.Def_dusart_mesh_upper_group507_part08
import Definitions.hex_37.hex_09.Def_dusart_mesh_upper_group507_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g507 : DusartNumeric.GenericSpec 6894772480 6911549696 6894688611654749 6911488435812073 := by
 intro S step compose
 exact (compose (g507_part0 S step @compose) (compose (g507_part1 S step @compose) (compose (g507_part2 S step @compose) (compose (g507_part3 S step @compose) (compose (g507_part4 S step @compose) (compose (g507_part5 S step @compose) (compose (g507_part6 S step @compose) (compose (g507_part7 S step @compose) (compose (g507_part8 S step @compose) (g507_part9 S step @compose))))))))))
end DusartFinitePlain


