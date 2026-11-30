-- Prove2me | Definitions.hex_01.hex_76.Def_dusart_mesh_upper_group374
-- name    : dusart_mesh_upper_group374
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:36:10.050348+00:00
-- url     : https://prove2.me/theorems/01762877-f544-4f9a-80ab-81920a441315
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_8b.hex_a6.Def_dusart_mesh_upper_group374_part00
import Definitions.hex_73.hex_e4.Def_dusart_mesh_upper_group374_part01
import Definitions.hex_cd.hex_ef.Def_dusart_mesh_upper_group374_part02
import Definitions.hex_c6.hex_97.Def_dusart_mesh_upper_group374_part03
import Definitions.hex_90.hex_a2.Def_dusart_mesh_upper_group374_part04
import Definitions.hex_7b.hex_a2.Def_dusart_mesh_upper_group374_part05
import Definitions.hex_e8.hex_96.Def_dusart_mesh_upper_group374_part06
import Definitions.hex_b3.hex_e5.Def_dusart_mesh_upper_group374_part07
import Definitions.hex_cf.hex_46.Def_dusart_mesh_upper_group374_part08
import Definitions.hex_ac.hex_0e.Def_dusart_mesh_upper_group374_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g374 : DusartNumeric.GenericSpec 4663402752 4680179968 4663332238770371 4680117199521150 := by
 intro S step compose
 exact (compose (g374_part0 S step @compose) (compose (g374_part1 S step @compose) (compose (g374_part2 S step @compose) (compose (g374_part3 S step @compose) (compose (g374_part4 S step @compose) (compose (g374_part5 S step @compose) (compose (g374_part6 S step @compose) (compose (g374_part7 S step @compose) (compose (g374_part8 S step @compose) (g374_part9 S step @compose))))))))))
end DusartFinitePlain


