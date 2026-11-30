-- Prove2me | Definitions.hex_89.hex_af.Def_dusart_mesh_upper_group262
-- name    : dusart_mesh_upper_group262
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:08:23.683189+00:00
-- url     : https://prove2.me/theorems/89afd8d0-67d6-4f89-8b10-b76d76795050
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_bc.hex_61.Def_dusart_mesh_upper_group262_part00
import Definitions.hex_ac.hex_08.Def_dusart_mesh_upper_group262_part01
import Definitions.hex_42.hex_1c.Def_dusart_mesh_upper_group262_part02
import Definitions.hex_2d.hex_aa.Def_dusart_mesh_upper_group262_part03
import Definitions.hex_c2.hex_4b.Def_dusart_mesh_upper_group262_part04
import Definitions.hex_9f.hex_d2.Def_dusart_mesh_upper_group262_part05
import Definitions.hex_02.hex_83.Def_dusart_mesh_upper_group262_part06
import Definitions.hex_80.hex_50.Def_dusart_mesh_upper_group262_part07
import Definitions.hex_b9.hex_f4.Def_dusart_mesh_upper_group262_part08
import Definitions.hex_74.hex_ad.Def_dusart_mesh_upper_group262_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g262 : DusartNumeric.GenericSpec 2784354560 2801131776 2784303968943520 2801078088987278 := by
 intro S step compose
 exact (compose (g262_part0 S step @compose) (compose (g262_part1 S step @compose) (compose (g262_part2 S step @compose) (compose (g262_part3 S step @compose) (compose (g262_part4 S step @compose) (compose (g262_part5 S step @compose) (compose (g262_part6 S step @compose) (compose (g262_part7 S step @compose) (compose (g262_part8 S step @compose) (g262_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g262


