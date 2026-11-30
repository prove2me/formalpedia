-- Prove2me | Definitions.hex_0a.hex_4f.Def_dusart_mesh_upper_group195
-- name    : dusart_mesh_upper_group195
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:00:21.217341+00:00
-- url     : https://prove2.me/theorems/0a4f7a83-6581-4f26-bed6-5d121b60314c
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_39.hex_57.Def_dusart_mesh_upper_group195_part00
import Definitions.hex_bd.hex_16.Def_dusart_mesh_upper_group195_part01
import Definitions.hex_a6.hex_a0.Def_dusart_mesh_upper_group195_part02
import Definitions.hex_00.hex_4d.Def_dusart_mesh_upper_group195_part03
import Definitions.hex_70.hex_36.Def_dusart_mesh_upper_group195_part04
import Definitions.hex_f8.hex_c9.Def_dusart_mesh_upper_group195_part05
import Definitions.hex_ee.hex_a0.Def_dusart_mesh_upper_group195_part06
import Definitions.hex_9f.hex_69.Def_dusart_mesh_upper_group195_part07
import Definitions.hex_e0.hex_3f.Def_dusart_mesh_upper_group195_part08
import Definitions.hex_0c.hex_d0.Def_dusart_mesh_upper_group195_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g195 : DusartNumeric.GenericSpec 1660281088 1677058304 1660238725895404 1677016556515802 := by
 intro S step compose
 exact (compose (g195_part0 S step @compose) (compose (g195_part1 S step @compose) (compose (g195_part2 S step @compose) (compose (g195_part3 S step @compose) (compose (g195_part4 S step @compose) (compose (g195_part5 S step @compose) (compose (g195_part6 S step @compose) (compose (g195_part7 S step @compose) (compose (g195_part8 S step @compose) (g195_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g195


