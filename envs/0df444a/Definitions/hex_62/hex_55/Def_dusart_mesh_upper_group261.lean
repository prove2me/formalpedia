-- Prove2me | Definitions.hex_62.hex_55.Def_dusart_mesh_upper_group261
-- name    : dusart_mesh_upper_group261
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:02:23.025169+00:00
-- url     : https://prove2.me/theorems/62558820-5052-4db8-81d5-ae315007704f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b2.hex_4e.Def_dusart_mesh_upper_group261_part00
import Definitions.hex_6b.hex_08.Def_dusart_mesh_upper_group261_part01
import Definitions.hex_eb.hex_f5.Def_dusart_mesh_upper_group261_part02
import Definitions.hex_4c.hex_ca.Def_dusart_mesh_upper_group261_part03
import Definitions.hex_72.hex_5b.Def_dusart_mesh_upper_group261_part04
import Definitions.hex_8c.hex_0d.Def_dusart_mesh_upper_group261_part05
import Definitions.hex_7f.hex_ec.Def_dusart_mesh_upper_group261_part06
import Definitions.hex_2b.hex_09.Def_dusart_mesh_upper_group261_part07
import Definitions.hex_9f.hex_c4.Def_dusart_mesh_upper_group261_part08
import Definitions.hex_e3.hex_c2.Def_dusart_mesh_upper_group261_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g261 : DusartNumeric.GenericSpec 2767577344 2784354560 2767518079463206 2784303968943520 := by
 intro S step compose
 exact (compose (g261_part0 S step @compose) (compose (g261_part1 S step @compose) (compose (g261_part2 S step @compose) (compose (g261_part3 S step @compose) (compose (g261_part4 S step @compose) (compose (g261_part5 S step @compose) (compose (g261_part6 S step @compose) (compose (g261_part7 S step @compose) (compose (g261_part8 S step @compose) (g261_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g261


