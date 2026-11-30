-- Prove2me | Definitions.hex_a6.hex_e2.Def_dusart_mesh_upper_group337
-- name    : dusart_mesh_upper_group337
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:29:17.163655+00:00
-- url     : https://prove2.me/theorems/a6e238aa-95cd-41b2-b2b0-1ed7475fcfd8
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_8a.hex_31.Def_dusart_mesh_upper_group337_part00
import Definitions.hex_0a.hex_61.Def_dusart_mesh_upper_group337_part01
import Definitions.hex_c6.hex_75.Def_dusart_mesh_upper_group337_part02
import Definitions.hex_a2.hex_7f.Def_dusart_mesh_upper_group337_part03
import Definitions.hex_0d.hex_b4.Def_dusart_mesh_upper_group337_part04
import Definitions.hex_b6.hex_13.Def_dusart_mesh_upper_group337_part05
import Definitions.hex_9f.hex_09.Def_dusart_mesh_upper_group337_part06
import Definitions.hex_64.hex_a8.Def_dusart_mesh_upper_group337_part07
import Definitions.hex_3b.hex_f1.Def_dusart_mesh_upper_group337_part08
import Definitions.hex_08.hex_a2.Def_dusart_mesh_upper_group337_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g337 : DusartNumeric.GenericSpec 4042645760 4059422976 4042586689850676 4059363188859537 := by
 intro S step compose
 exact (compose (g337_part0 S step @compose) (compose (g337_part1 S step @compose) (compose (g337_part2 S step @compose) (compose (g337_part3 S step @compose) (compose (g337_part4 S step @compose) (compose (g337_part5 S step @compose) (compose (g337_part6 S step @compose) (compose (g337_part7 S step @compose) (compose (g337_part8 S step @compose) (g337_part9 S step @compose))))))))))
end DusartFinitePlain


