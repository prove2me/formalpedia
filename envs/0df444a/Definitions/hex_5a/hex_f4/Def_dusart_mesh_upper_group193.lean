-- Prove2me | Definitions.hex_5a.hex_f4.Def_dusart_mesh_upper_group193
-- name    : dusart_mesh_upper_group193
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:02:07.763983+00:00
-- url     : https://prove2.me/theorems/5af4611c-2bcc-4c45-a39e-47be8589f824
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_1b.hex_c7.Def_dusart_mesh_upper_group193_part00
import Definitions.hex_0c.hex_38.Def_dusart_mesh_upper_group193_part01
import Definitions.hex_1d.hex_38.Def_dusart_mesh_upper_group193_part02
import Definitions.hex_56.hex_3a.Def_dusart_mesh_upper_group193_part03
import Definitions.hex_b8.hex_ba.Def_dusart_mesh_upper_group193_part04
import Definitions.hex_70.hex_15.Def_dusart_mesh_upper_group193_part05
import Definitions.hex_ed.hex_6f.Def_dusart_mesh_upper_group193_part06
import Definitions.hex_8c.hex_3f.Def_dusart_mesh_upper_group193_part07
import Definitions.hex_1b.hex_fa.Def_dusart_mesh_upper_group193_part08
import Definitions.hex_7d.hex_33.Def_dusart_mesh_upper_group193_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g193 : DusartNumeric.GenericSpec 1626726656 1643503872 1626690639305991 1643480000053453 := by
 intro S step compose
 exact (compose (g193_part0 S step @compose) (compose (g193_part1 S step @compose) (compose (g193_part2 S step @compose) (compose (g193_part3 S step @compose) (compose (g193_part4 S step @compose) (compose (g193_part5 S step @compose) (compose (g193_part6 S step @compose) (compose (g193_part7 S step @compose) (compose (g193_part8 S step @compose) (g193_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g193


