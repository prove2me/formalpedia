-- Prove2me | Definitions.hex_94.hex_e9.Def_dusart_mesh_upper_group667
-- name    : dusart_mesh_upper_group667
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:15:31.34924+00:00
-- url     : https://prove2.me/theorems/94e96ddc-d716-4bbe-94a8-0de54731bb42
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_49.hex_4c.Def_dusart_mesh_upper_group667_part00
import Definitions.hex_92.hex_80.Def_dusart_mesh_upper_group667_part01
import Definitions.hex_07.hex_18.Def_dusart_mesh_upper_group667_part02
import Definitions.hex_7d.hex_8f.Def_dusart_mesh_upper_group667_part03
import Definitions.hex_ba.hex_42.Def_dusart_mesh_upper_group667_part04
import Definitions.hex_0d.hex_b4.Def_dusart_mesh_upper_group667_part05
import Definitions.hex_f3.hex_3c.Def_dusart_mesh_upper_group667_part06
import Definitions.hex_aa.hex_e6.Def_dusart_mesh_upper_group667_part07
import Definitions.hex_f4.hex_b8.Def_dusart_mesh_upper_group667_part08
import Definitions.hex_a2.hex_f8.Def_dusart_mesh_upper_group667_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g667 : DusartNumeric.GenericSpec 9579127040 9595904256 9579029449772796 9595810911531418 := by
 intro S step compose
 exact (compose (g667_part0 S step @compose) (compose (g667_part1 S step @compose) (compose (g667_part2 S step @compose) (compose (g667_part3 S step @compose) (compose (g667_part4 S step @compose) (compose (g667_part5 S step @compose) (compose (g667_part6 S step @compose) (compose (g667_part7 S step @compose) (compose (g667_part8 S step @compose) (g667_part9 S step @compose))))))))))
end DusartFinitePlain


