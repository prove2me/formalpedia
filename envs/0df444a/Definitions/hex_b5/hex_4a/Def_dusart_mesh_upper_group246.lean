-- Prove2me | Definitions.hex_b5.hex_4a.Def_dusart_mesh_upper_group246
-- name    : dusart_mesh_upper_group246
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:07:28.195744+00:00
-- url     : https://prove2.me/theorems/b54aa333-876e-4a2e-9ff3-b7a7cd2a37b9
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_0b.hex_e0.Def_dusart_mesh_upper_group246_part00
import Definitions.hex_bf.hex_48.Def_dusart_mesh_upper_group246_part01
import Definitions.hex_13.hex_a2.Def_dusart_mesh_upper_group246_part02
import Definitions.hex_e5.hex_3d.Def_dusart_mesh_upper_group246_part03
import Definitions.hex_24.hex_80.Def_dusart_mesh_upper_group246_part04
import Definitions.hex_d5.hex_32.Def_dusart_mesh_upper_group246_part05
import Definitions.hex_0e.hex_3e.Def_dusart_mesh_upper_group246_part06
import Definitions.hex_b5.hex_36.Def_dusart_mesh_upper_group246_part07
import Definitions.hex_53.hex_66.Def_dusart_mesh_upper_group246_part08
import Definitions.hex_42.hex_8d.Def_dusart_mesh_upper_group246_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g246 : DusartNumeric.GenericSpec 2515919104 2532696320 2515867244804953 2532649940210397 := by
 intro S step compose
 exact (compose (g246_part0 S step @compose) (compose (g246_part1 S step @compose) (compose (g246_part2 S step @compose) (compose (g246_part3 S step @compose) (compose (g246_part4 S step @compose) (compose (g246_part5 S step @compose) (compose (g246_part6 S step @compose) (compose (g246_part7 S step @compose) (compose (g246_part8 S step @compose) (g246_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g246


