-- Prove2me | Definitions.hex_d7.hex_d7.Def_dusart_mesh_upper_group239
-- name    : dusart_mesh_upper_group239
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:06:41.154016+00:00
-- url     : https://prove2.me/theorems/d7d71747-396d-4c50-a1e4-efa7912bda66
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e9.hex_32.Def_dusart_mesh_upper_group239_part00
import Definitions.hex_f9.hex_e4.Def_dusart_mesh_upper_group239_part01
import Definitions.hex_b1.hex_0d.Def_dusart_mesh_upper_group239_part02
import Definitions.hex_5c.hex_2a.Def_dusart_mesh_upper_group239_part03
import Definitions.hex_bd.hex_5c.Def_dusart_mesh_upper_group239_part04
import Definitions.hex_41.hex_4d.Def_dusart_mesh_upper_group239_part05
import Definitions.hex_f1.hex_ef.Def_dusart_mesh_upper_group239_part06
import Definitions.hex_a0.hex_41.Def_dusart_mesh_upper_group239_part07
import Definitions.hex_fa.hex_1e.Def_dusart_mesh_upper_group239_part08
import Definitions.hex_40.hex_be.Def_dusart_mesh_upper_group239_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g239 : DusartNumeric.GenericSpec 2398478592 2415255808 2398429711850490 2415200123007171 := by
 intro S step compose
 exact (compose (g239_part0 S step @compose) (compose (g239_part1 S step @compose) (compose (g239_part2 S step @compose) (compose (g239_part3 S step @compose) (compose (g239_part4 S step @compose) (compose (g239_part5 S step @compose) (compose (g239_part6 S step @compose) (compose (g239_part7 S step @compose) (compose (g239_part8 S step @compose) (g239_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g239


