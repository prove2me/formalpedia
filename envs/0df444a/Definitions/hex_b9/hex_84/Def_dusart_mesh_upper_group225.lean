-- Prove2me | Definitions.hex_b9.hex_84.Def_dusart_mesh_upper_group225
-- name    : dusart_mesh_upper_group225
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:01:53.100943+00:00
-- url     : https://prove2.me/theorems/b98474eb-0556-4c87-acd8-36d2952ec13f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c6.hex_d4.Def_dusart_mesh_upper_group225_part00
import Definitions.hex_f7.hex_ca.Def_dusart_mesh_upper_group225_part01
import Definitions.hex_ae.hex_04.Def_dusart_mesh_upper_group225_part02
import Definitions.hex_f6.hex_e7.Def_dusart_mesh_upper_group225_part03
import Definitions.hex_25.hex_2e.Def_dusart_mesh_upper_group225_part04
import Definitions.hex_3b.hex_e4.Def_dusart_mesh_upper_group225_part05
import Definitions.hex_de.hex_5a.Def_dusart_mesh_upper_group225_part06
import Definitions.hex_cc.hex_8c.Def_dusart_mesh_upper_group225_part07
import Definitions.hex_7e.hex_12.Def_dusart_mesh_upper_group225_part08
import Definitions.hex_c8.hex_0d.Def_dusart_mesh_upper_group225_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g225 : DusartNumeric.GenericSpec 2163597568 2180374784 2163552977765076 2180335408068253 := by
 intro S step compose
 exact (compose (g225_part0 S step @compose) (compose (g225_part1 S step @compose) (compose (g225_part2 S step @compose) (compose (g225_part3 S step @compose) (compose (g225_part4 S step @compose) (compose (g225_part5 S step @compose) (compose (g225_part6 S step @compose) (compose (g225_part7 S step @compose) (compose (g225_part8 S step @compose) (g225_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g225


