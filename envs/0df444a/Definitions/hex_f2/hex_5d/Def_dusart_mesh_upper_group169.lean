-- Prove2me | Definitions.hex_f2.hex_5d.Def_dusart_mesh_upper_group169
-- name    : dusart_mesh_upper_group169
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:59:29.947798+00:00
-- url     : https://prove2.me/theorems/f25d141b-3d5c-4dee-b2ad-bf7cad40cb66
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_8d.hex_93.Def_dusart_mesh_upper_group169_part00
import Definitions.hex_9e.hex_7e.Def_dusart_mesh_upper_group169_part01
import Definitions.hex_45.hex_7d.Def_dusart_mesh_upper_group169_part02
import Definitions.hex_81.hex_8a.Def_dusart_mesh_upper_group169_part03
import Definitions.hex_45.hex_c3.Def_dusart_mesh_upper_group169_part04
import Definitions.hex_28.hex_ec.Def_dusart_mesh_upper_group169_part05
import Definitions.hex_a5.hex_63.Def_dusart_mesh_upper_group169_part06
import Definitions.hex_24.hex_b4.Def_dusart_mesh_upper_group169_part07
import Definitions.hex_bb.hex_ef.Def_dusart_mesh_upper_group169_part08
import Definitions.hex_29.hex_6b.Def_dusart_mesh_upper_group169_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g169 : DusartNumeric.GenericSpec 1224073472 1240850688 1224038429973267 1240804140420313 := by
 intro S step compose
 exact (compose (g169_part0 S step @compose) (compose (g169_part1 S step @compose) (compose (g169_part2 S step @compose) (compose (g169_part3 S step @compose) (compose (g169_part4 S step @compose) (compose (g169_part5 S step @compose) (compose (g169_part6 S step @compose) (compose (g169_part7 S step @compose) (compose (g169_part8 S step @compose) (g169_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g169


