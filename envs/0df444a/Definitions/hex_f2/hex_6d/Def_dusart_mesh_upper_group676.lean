-- Prove2me | Definitions.hex_f2.hex_6d.Def_dusart_mesh_upper_group676
-- name    : dusart_mesh_upper_group676
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:17:19.602983+00:00
-- url     : https://prove2.me/theorems/f26dc2f5-c606-4a70-acb2-cbd56ea061bf
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c1.hex_77.Def_dusart_mesh_upper_group676_part00
import Definitions.hex_7c.hex_f6.Def_dusart_mesh_upper_group676_part01
import Definitions.hex_4d.hex_ad.Def_dusart_mesh_upper_group676_part02
import Definitions.hex_08.hex_59.Def_dusart_mesh_upper_group676_part03
import Definitions.hex_c5.hex_78.Def_dusart_mesh_upper_group676_part04
import Definitions.hex_a5.hex_2e.Def_dusart_mesh_upper_group676_part05
import Definitions.hex_c4.hex_66.Def_dusart_mesh_upper_group676_part06
import Definitions.hex_93.hex_8a.Def_dusart_mesh_upper_group676_part07
import Definitions.hex_a4.hex_b6.Def_dusart_mesh_upper_group676_part08
import Definitions.hex_86.hex_55.Def_dusart_mesh_upper_group676_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g676 : DusartNumeric.GenericSpec 9730121984 9746899200 9730071355745047 9746855096141681 := by
 intro S step compose
 exact (compose (g676_part0 S step @compose) (compose (g676_part1 S step @compose) (compose (g676_part2 S step @compose) (compose (g676_part3 S step @compose) (compose (g676_part4 S step @compose) (compose (g676_part5 S step @compose) (compose (g676_part6 S step @compose) (compose (g676_part7 S step @compose) (compose (g676_part8 S step @compose) (g676_part9 S step @compose))))))))))
end DusartFinitePlain


