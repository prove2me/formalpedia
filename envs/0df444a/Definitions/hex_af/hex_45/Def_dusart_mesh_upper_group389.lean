-- Prove2me | Definitions.hex_af.hex_45.Def_dusart_mesh_upper_group389
-- name    : dusart_mesh_upper_group389
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:39:14.585931+00:00
-- url     : https://prove2.me/theorems/af45448a-f668-4108-bf3d-b08c6edbde60
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c0.hex_c4.Def_dusart_mesh_upper_group389_part00
import Definitions.hex_52.hex_8f.Def_dusart_mesh_upper_group389_part01
import Definitions.hex_05.hex_78.Def_dusart_mesh_upper_group389_part02
import Definitions.hex_26.hex_d1.Def_dusart_mesh_upper_group389_part03
import Definitions.hex_65.hex_ca.Def_dusart_mesh_upper_group389_part04
import Definitions.hex_77.hex_cb.Def_dusart_mesh_upper_group389_part05
import Definitions.hex_ce.hex_08.Def_dusart_mesh_upper_group389_part06
import Definitions.hex_38.hex_4c.Def_dusart_mesh_upper_group389_part07
import Definitions.hex_52.hex_ed.Def_dusart_mesh_upper_group389_part08
import Definitions.hex_f7.hex_24.Def_dusart_mesh_upper_group389_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g389 : DusartNumeric.GenericSpec 4915060992 4931838208 4914992590459253 4931767670550440 := by
 intro S step compose
 exact (compose (g389_part0 S step @compose) (compose (g389_part1 S step @compose) (compose (g389_part2 S step @compose) (compose (g389_part3 S step @compose) (compose (g389_part4 S step @compose) (compose (g389_part5 S step @compose) (compose (g389_part6 S step @compose) (compose (g389_part7 S step @compose) (compose (g389_part8 S step @compose) (g389_part9 S step @compose))))))))))
end DusartFinitePlain


